module

public import PhysicalMemory.TableReplay

/-!
# Recovering the comparisons from tags

At an ordinary register a designated reader records every tag in order.
For an isolated pair, the first writer reads the second tag. Forwarding
makes that read certify the required order even on a changed schedule.
Auxiliary reads are inserted only in this proof. They never introduce a
new thread, register or write.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} {D E : Table I R} {S U : Set (Probe I R)}
  {t u : Probe I R → ℝ} {special : R → Prop} {reader : R → I}

private theorem Replay.observe (rep : Replay D E U t u) (hm : Set.InjOn (view D t) U)
    {r w : Probe I R} (hr : r ∈ U) (rd : r.wr = false)
    (cl : Clear U t (view D t) r) (hl : Last U (view D t) r w) (other : w.i ≠ r.i) :
    Last U (view E u) r w ∧ Clear U t (view E u) r := by
  rcases rep.reads r hr rd cl with ⟨hn, _⟩ | ⟨v,hv,hv'⟩
  · exact False.elim ((hn w hl.1).not_ge hl.2.1)
  · have eq := hm hv.1.1 hl.1.1 (le_antisymm (hl.2.2 v hv.1 hv.2.1) (hv.2.2 w hl.1 hl.2.1))
    subst v
    exact hv' other

/-- A finite set of probes augmented with reads by each thread just
after each landing, translated to the appropriate local issue time. -/
structure Recordings (D E : Table I R) (S U : Set (Probe I R)) (t u : Probe I R → ℝ)
    (read : Probe I R → I → Probe I R) : Prop where
  sub : S ⊆ U
  old : ∀ w ∈ U, w.wr = true → w ∈ S
  replay : Replay D E U t u
  inj : Set.InjOn (view D t) U
  issue : ∀ p ∈ S, ∀ q ∈ S, p.t < q.t → t p < t q
  marks : ∀ p ∈ S, ∀ q ∈ S, p.eff D < q.eff D → view D t p < view D t q
  mem : ∀ p ∈ S, ∀ i, read p i ∈ U
  data : ∀ p i, (read p i).i = i ∧ (read p i).x = p.x ∧ (read p i).wr = false
  last : ∀ p ∈ S, p.wr = true → ∀ i, Last U (view D t) (read p i) p
  follows : ∀ p ∈ S, ∀ q ∈ S, ∀ i, p.eff D < q.eff D → t (read p i) < t (read q i) ∨ p.x ≠ q.x
  after : ∀ p ∈ S, ∀ q ∈ S, ∀ i, p.t < q.eff D + D.back i q.x → t p < t (read q i)
  before : ∀ p ∈ S, ∀ q ∈ S, ∀ i, p.x = q.x → q.eff D + D.back i q.x < p.t → t (read q i) < t p

section
variable [Finite I] [Finite R]

private theorem recordings (inc : Includes D E) (hs : S.Finite)
    (heff : Set.InjOn (fun p => p.eff D) S) :
    ∃ U t u read, Recordings D E S U t u read := by
  let views := fun z : Probe I R × I => z.1.t - D.back z.2 z.1.x
  let T := (fun p => p.eff D) '' S ∪ views '' (S ×ˢ Set.univ)
  have fin : T.Finite := (hs.image _).union ((hs.prod (Set.finite_univ (α := I))).image _)
  obtain ⟨ε, hε, gap⟩ := probeSpacing _ fin
  have gm (p) (hp : p ∈ S) : p.eff D ∈ T := .inl ⟨p,hp,rfl⟩
  have gv (p) (hp : p ∈ S) (i) : p.t - D.back i p.x ∈ T :=
    .inr ⟨(p,i),⟨hp,trivial⟩,rfl⟩
  let read (w : Probe I R) (i : I) : Probe I R := ⟨i,w.x,false,w.eff D + D.back i w.x + ε/2⟩
  let U := S ∪ (fun z : Probe I R × I => read z.1 z.2) '' (S ×ˢ Set.univ)
  have sub : S ⊆ U := Set.subset_union_left
  have mem (p) (hp : p ∈ S) (i) : read p i ∈ U := .inr ⟨(p,i),⟨hp,trivial⟩,rfl⟩
  have old (p) (hp : p ∈ U) (hw : p.wr = true) : p ∈ S := by
    rcases hp with h | ⟨⟨_,_⟩,_,rfl⟩
    exact h
    cases hw
  have hu : U.Finite := hs.union ((hs.prod (Set.finite_univ (α := I))).image _)
  obtain ⟨t, ht, hm, ht', hm', _⟩ := perturb D U hu
  obtain ⟨u, rep⟩ := inc.replay hu t ht hm
  refine ⟨U,t,u,read,sub,old,rep,hm,fun p hp q hq => ht' p (sub hp) q (sub hq),
    fun p hp q hq => hm' p (sub hp) q (sub hq),mem,fun _ _ => ⟨rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  · intro p hp hw i
    have eq : (read p i).eff D = p.eff D + ε/2 := by
      simp [Probe.eff, Probe.shift, read]; ring
    refine ⟨⟨sub hp,hw,rfl⟩,(hm' p (sub hp) _ (mem p hp i) (by rw [eq]; linarith)).le,?_⟩
    intro q hq hle
    have hs' := old q hq.1 hq.2.1
    rcases lt_trichotomy (q.eff D) (p.eff D) with h | h | h
    · exact (hm' q hq.1 p (sub hp) h).le
    · exact (heff hs' hp h) ▸ le_rfl
    · have hg := gap _ (gm p hp) _ (gm q hs') h
      exact False.elim ((hm' _ (mem p hp i) q hq.1 (by rw [eq]; linarith)).not_ge hle)
  · intro p hp q hq i h
    by_cases hx : p.x = q.x
    · left
      apply ht' _ (mem p hp i) _ (mem q hq i)
      dsimp [read]
      rw [hx]
      linarith
    · exact Or.inr hx
  · intro p hp q hq i h
    apply ht' p (sub hp) _ (mem q hq i)
    dsimp [read]
    linarith
  · intro p hp q hq i hx h
    have hg := gap _ (gm q hq) _ (gv p hp i) (by rw [hx]; linarith)
    apply ht' _ (mem q hq i) p (sub hp)
    dsimp [read]
    rw [hx] at hg
    linarith

end

namespace Recordings

variable {read : Probe I R → I → Probe I R} (a : Recordings D E S U t u read)
  (roles : Roles S special reader)

include a roles

/-- Observing each ordinary landing on the same thread forces their order. -/
private theorem land {p q : Probe I R} (hp : p ∈ S) (hq : q ∈ S) (hx : p.x = q.x)
    (hn : ¬special p.x) (wp : p.wr = true) (wq : q.wr = true) (hlt : p.eff D < q.eff D) :
    view E u p < view E u q := by
  let i := reader p.x
  have seen (w : Probe I R) (hw : w ∈ S) (ww : w.wr = true) (he : w.x = p.x) :
      Last U (view E u) (read w i) w := by
    have hr (z : Probe I R) (hz : z ∈ S) (zw : z.wr = true) (zx : z.x = p.x) :
        z.i ≠ (read w i).i := by
      rw [(a.data w i).1]
      have h := roles.observer z hz (by rwa [zx]) zw
      rwa [zx] at h
    refine (a.replay.observe a.inj (a.mem w hw i) (a.data w i).2.2 ?_
      (a.last w hw ww i) (hr w hw ww he)).1
    exact fun z hz hi => False.elim (hr z (a.old z hz.1 hz.2.1) hz.2.1
      (hz.2.2.trans ((a.data w i).2.1.trans he)) hi)
  have sp := seen p hp wp rfl
  have sq := seen q hq wq hx.symm
  have h := a.replay.issue _ (a.mem p hp i) _ (a.mem q hq i)
    ((a.data p i).1.trans (a.data q i).1.symm) ((a.follows p hp q hq i hlt).resolve_right (not_not.mpr hx))
  have le : view E u (read p i) < view E u (read q i) := by
    simp only [view, Probe.shift, (a.data p i).2.2, (a.data q i).2.2,
      (a.data p i).1, (a.data q i).1, (a.data p i).2.1, (a.data q i).2.1, hx]
    exact add_lt_add_left h _
  exact lt_of_le_of_ne (sq.2.2 p ⟨a.sub hp,wp,hx.trans (a.data q i).2.1.symm⟩ (sp.2.1.trans le.le))
    (a.replay.unique p (a.sub hp) q (a.sub hq) wp wq hx (fun he => hlt.ne (he ▸ rfl)))

/-- With landing order known, the observed tag determines the entire
initial segment visible to a read that cannot forward. -/
private theorem known (hne : Set.InjOn (fun p => p.eff D) S) {p r : Probe I R} (hp : p ∈ S) (hr : r ∈ S) (hx : p.x = r.x)
    (hn : ¬special p.x) (wp : p.wr = true) (rd : r.wr = false) :
    view D t p ≤ view D t r ↔ view E u p ≤ view E u r := by
  have no (z : Probe I R) (hz : Writes U r z) : z.i ≠ r.i := by
    intro he
    have hw := roles.fixed z (a.old z hz.1 hz.2.1) r hr hz.2.2 he
    rw [hz.2.1, rd] at hw
    contradiction
  have hwr : Writes U r p := ⟨a.sub hp,wp,hx⟩
  rcases a.replay.reads r (a.sub hr) rd (fun z hz hi => False.elim (no _ hz hi))
    with ⟨h1,h2⟩ | ⟨w,hw,h'⟩
  · exact iff_of_false (h1 _ hwr).not_ge (h2 _ hwr).not_ge
  have hw' := (h' (no _ hw.1)).1
  have sw := a.old w hw.1.1 hw.1.2.1
  have he := hx.trans hw.1.2.2.symm
  rcases lt_trichotomy (p.eff D) (w.eff D) with h | h | h
  · exact iff_of_true ((a.marks p hp w sw h).le.trans hw.2.1)
      ((a.land roles hp sw he hn wp hw.1.2.1 h).le.trans hw'.2.1)
  · by_cases eq : p = w
    · subst w; exact iff_of_true hw.2.1 hw'.2.1
    · exact False.elim (eq (hne hp sw h))
  · exact iff_of_false (fun hk => (a.marks w sw p hp h).not_ge (hw.2.2 p hwr hk))
      (fun hk => (a.land roles sw hp he.symm (by rwa [← he]) hw.1.2.1 wp h).not_ge (hw'.2.2 p hwr hk))

omit roles in
private theorem isolated {p q : Probe I R} (hp : p ∈ S) (hq : q ∈ S) (hx : p.x = q.x)
    (wp : p.wr = true) (wq : q.wr = true) (iso : Isolated D S p q) :
    view E u p < view E u q := by
  let r := read q p.i
  have dat := a.data q p.i
  have ww : Writes U r p := ⟨a.sub hp,wp,hx.trans dat.2.1.symm⟩
  have earlier : t p < t r := by
    apply a.after p hp q hq
    have ht := iso.2.1
    simp only [Probe.eff, Probe.shift, wp, ite_true] at ht
    unfold Probe.eff Probe.shift
    linarith [D.send_nonneg p.i p.x, D.back_nonneg p.i q.x]
  have cl : Clear U t (view D t) r := by
    intro z hz hi hb
    have hs := a.old _ hz.1 hz.2.1
    have hi' := hi.trans dat.1
    have hx' := hz.2.2.trans ww.2.2.symm
    by_cases e : z = p
    · subst z; exact (a.marks p hp q hq iso.2.1).le.trans (a.last q hq wq p.i).2.1
    have ne : z ≠ q := fun h => iso.1 (hi'.symm.trans (congrArg Probe.i h))
    rcases iso.2.2 z hs hx' e ne with h | h
    · exact (a.marks z hs q hq (h.trans iso.2.1)).le.trans (a.last q hq wq p.i).2.1
    · apply False.elim
      apply hb.not_ge
      apply le_of_lt
      apply a.before z hs q hq _ (hx'.trans hx)
      simp only [Probe.eff, Probe.shift, hz.2.1, ite_true, hi', hx'] at h
      rw [← hx]
      unfold Probe.eff Probe.shift
      linarith
  obtain ⟨h,c⟩ := a.replay.observe a.inj (a.mem q hq p.i) dat.2.2 cl
    (a.last q hq wq p.i) (fun he => iso.1 (he.trans dat.1).symm)
  exact lt_of_le_of_ne (h.2.2 p ww (c p ww dat.1.symm earlier))
    (a.replay.unique p (a.sub hp) q (a.sub hq) wp wq hx (fun h => iso.1 (congrArg Probe.i h)))

end Recordings

variable [Finite I] [Finite R]

private theorem Includes.regular (inc : Includes D E) (hs : S.Finite)
    (heff : Set.InjOn (fun p => p.eff D) S) (roles : Roles S special reader) :
    ∃ u, Preserves D E S special u := by
  obtain ⟨U,t,u,read,a⟩ := recordings inc hs heff
  refine ⟨u, fun p hp q hq hi ht => a.replay.issue p (a.sub hp) q (a.sub hq) hi
    (a.issue p hp q hq ht), ?_, fun _ hp _ hq => a.land roles hp hq, ?_⟩
  · intro p hp q hq hx hn wo h
    cases wp : p.wr <;> cases wq : q.wr
    · simp [wp,wq] at wo
    · exact (lt_of_not_ge (mt (a.known roles heff hq hp hx.symm (by rwa [← hx]) wq wp).mpr
        (a.marks p hp q hq h).not_ge)).le
    · exact (a.known roles heff hp hq hx hn wp wq).mp (a.marks p hp q hq h).le
    · exact (a.land roles hp hq hx hn wp wq h).le
  · intro p hp q hq hx sp h
    exact a.isolated hp hq hx (roles.writes p hp sp) (roles.writes q hq (by rwa [← hx])) h

/-- Break incidental ties before adding the observing reads. Strict
comparisons and the extra clearance around isolated pairs survive. -/
theorem Includes.transfers (inc : Includes D E) : Transfers D E := by
  intro S hs special reader roles
  obtain ⟨f,_,inj,issue,eff,gap⟩ := perturb D S hs
  let g (p : Probe I R) : Probe I R := { p with t := f p }
  have reg : Set.InjOn (fun p => p.eff D) (g '' S) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ h
    exact congrArg g (inj hp hq h)
  have role : Roles (g '' S) special reader := by
    constructor
    · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
      exact roles.fixed p hp q hq
    · rintro _ ⟨p,hp,rfl⟩
      exact roles.observer p hp
    · rintro _ ⟨p,hp,rfl⟩
      exact roles.writes p hp
  obtain ⟨u,hu⟩ := inc.regular (hs.image g) reg role
  have mem (p) (hp : p ∈ S) : g p ∈ g '' S := ⟨p,hp,rfl⟩
  refine ⟨u ∘ g, ?_, ?_, ?_, ?_⟩
  · exact fun p hp q hq hi h => hu.issue _ (mem p hp) _ (mem q hq) hi (issue p hp q hq h)
  · exact fun p hp q hq hx hn wo h =>
      hu.ordinary _ (mem p hp) _ (mem q hq) hx hn wo (eff p hp q hq h)
  · exact fun p hp q hq hx hn wp wq h =>
      hu.land _ (mem p hp) _ (mem q hq) hx hn wp wq (eff p hp q hq h)
  · intro p hp q hq hx sp h
    refine hu.pair _ (mem p hp) _ (mem q hq) hx sp ⟨h.1, eff p hp q hq h.2.1, ?_⟩
    rintro _ ⟨z,hz,rfl⟩ he np nq
    exact (h.2.2 z hz he (mt (congrArg g) np) (mt (congrArg g) nq)).imp
      (eff z hz p hp) (gap p hp q hq z hz)

end PhysicalMemory.Fixed
