module

public import PhysicalMemory.RoundTest.Round

/-!
# A 34-event test for the round three-sphere

Delete the last target with signs (+,−,−). Cancel the first coordinate
of the remaining targets in pairs. The missing pair for (−,−) is supplied
by the functional at the first source itself, which vanishes there.
-/

@[expose] public section

namespace PhysicalMemory.RoundTest.Shorter

open Source Target Module

def omitted : Target := y₄ ⟨(true, false, false), by decide⟩

abbrev Mark := {i : Event // i ≠ .inr omitted}

def earlier (i j : Mark) := before i.val j.val

instance : IsStrictOrder Mark earlier where
  irrefl i := irrefl_of before i.val
  trans i j k := trans_of before (a := i.val) (b := j.val) (c := k.val)

theorem count : Fintype.card Mark = 34 := by decide

private def src (a : Source) : Mark := ⟨.inl a, by simp⟩
private def tgt (b : Target) (hb : b ≠ omitted) : Mark := ⟨.inr b, by simpa⟩

private theorem miss (i j : Mark) (h : earlier i j) :
    ∃ z, i ≠ z ∧ ¬earlier i z ∧ ¬earlier z i ∧ z ≠ j ∧ ¬earlier z j ∧ ¬earlier j z := by
  rcases i with ⟨x | x, hi⟩ <;> rcases j with ⟨y | y, hj⟩ <;> try contradiction
  obtain ⟨z, hz⟩ := exists_miss y
  refine ⟨src z, ?_, id, id, by simp [src], by simp [src, earlier, before, hz], id⟩
  intro he
  have he' : x = z := Sum.inl.inj (congrArg Subtype.val he)
  exact Bool.false_ne_true (hz.symm.trans (he' ▸ (show hit x y = true from h)))

private def last (a : Bool) (b : Bool × Bool) (hb : b ≠ (false, false)) : Mark :=
  tgt (y₄ ⟨(a,b), by simp [hb]⟩) (by simp [omitted, hb])

private def spare := last false (true, true) (by decide)

private def left (s : Triple) : Mark :=
  if hs : s ≠ (false, false, false) then src (x₄ ⟨s, hs⟩) else spare

variable {V : Type} [AddCommGroup V] [Module ℝ V] {u : Mark → V} {v : Mark → Dual ℝ V}

/-- The two missing sign lists can be handled after cancelling the first
coordinate. For each remaining pair of signs the final test stays strict. -/
private theorem fourth {x y z w : V} (d : Dual ℝ V)
    (dx : d x = 0) (dy : d y < 0) (dz : d z < 0) (dw : d w < 0)
    (h : ∀ (b : Bool × Bool), b ≠ (false, false) → ∀ a : Bool,
      ∃ k : Dual ℝ V, Signed a (k x) ∧ Signed b.1 (k y) ∧ Signed b.2 (k z) ∧ k w < 0) :
    ∃ k : Dual ℝ V, k x = 0 ∧ k y = 0 ∧ k z = 0 ∧ k w < 0 := by
  let ev := Dual.eval ℝ V
  have step (b : Bool × Bool) :
      ∃ k : Dual ℝ V, k x = 0 ∧ Signed b.1 (k y) ∧ Signed b.2 (k z) ∧ k w < 0 := by
    by_cases hb : b = (false, false)
    · subst b
      exact ⟨d, dx, dy, dz, dw⟩
    choose l hx hy hz hw using h b hb
    obtain ⟨k, hk, he⟩ := halve l (ev x) hx
    exact ⟨k, he, hk.signed (ev y) hy, hk.signed (ev z) hz,
      hk.neg (ev w) (fun a => (hw a).le) ⟨true, hw true⟩⟩
  choose l hx hy hz hw using step
  obtain ⟨k, hk, ky, kz⟩ := halve₂ l (ev y) (ev z) fun b => ⟨hy b, hz b⟩
  exact ⟨k, hk.zero (ev x) hx, ky, kz,
    hk.neg (ev w) (fun b => (hw b).le) ⟨default, hw default⟩⟩

theorem rank [FiniteDimensional ℝ V]
    (diag : ∀ i, v i (u i) = 0)
    (pos : ∀ i j, earlier i j → 0 < v j (u i))
    (neg : ∀ i j, i ≠ j → ¬earlier i j → ¬earlier j i → v j (u i) < 0) :
    7 ≤ finrank ℝ V := by
  have cross (a : Source) (b : Target) (hb : b ≠ omitted) :
      Signed (hit a b) (v (tgt b hb) (u (src a))) := by
    unfold Signed
    split
    · exact pos _ _ (by assumption : hit a b = true)
    · exact neg _ _ (by simp [src, tgt]) (by assumption : ¬ hit a b = true) id
  let F := fun a => tgt (y₁ a) (by simp [omitted])
  let G := fun b => tgt (y₂ b) (by simp [omitted])
  let H := fun c => tgt (y₃ c) (by simp [omitted])
  let x := u (src x₁)
  let ev := Dual.eval ℝ V
  obtain ⟨f, hf, fx⟩ := halve (fun a => v (F a)) (ev x)
    fun a => cross x₁ (y₁ a) (by simp [omitted])
  obtain ⟨y, hy, fy⟩ := halve (fun a => u (src (x₂ a))) f
    fun a => hf.signed (ev _) fun b => cross (x₂ a) (y₁ b) (by simp [omitted])
  obtain ⟨g, hg, gx, gy⟩ := halve₂ (fun b => v (G b)) (ev x) (ev y) fun b =>
    ⟨cross x₁ (y₂ b) (by simp [omitted]), hy.signed _ fun a => cross (x₂ a) (y₂ b) (by simp [omitted])⟩
  obtain ⟨z, hz, fz, gz⟩ := halve₂ (fun b => u (src (x₃ b))) f g fun b =>
    ⟨hf.signed (ev _) fun a => cross (x₃ b) (y₁ a) (by simp [omitted]),
      hg.signed (ev _) fun c => cross (x₃ b) (y₂ c) (by simp [omitted])⟩
  have R (c : Triple) : Signed c.1 (v (H c) x) ∧ Signed c.2.1 (v (H c) y) ∧
      Signed c.2.2 (v (H c) z) :=
    ⟨cross x₁ (y₃ c) (by simp [omitted]), hy.signed _ fun a => cross (x₂ a) (y₃ c) (by simp [omitted]),
      hz.signed _ fun b => cross (x₃ b) (y₃ c) (by simp [omitted])⟩
  obtain ⟨h, hh, h₁, h₂, h₃⟩ := halve₃ (fun c => v (H c)) (ev x) (ev y) (ev z) R
  have L (s : Triple) : Signed s.1 (f (u (left s))) ∧ Signed s.2.1 (g (u (left s))) ∧
      Signed s.2.2 (h (u (left s))) := by
    refine ⟨hf.signed (ev _) fun a => ?_, hg.signed (ev _) fun b => ?_, hh.signed (ev _) fun c => ?_⟩
    all_goals unfold left; split
    · exact cross (x₄ ⟨s, by assumption⟩) (y₁ a) (by simp [omitted])
    · rename_i he
      rw [not_not.mp he]
      exact neg _ _ (by simp [spare, last, F, tgt]) id id
    · exact cross (x₄ ⟨s, by assumption⟩) (y₂ b) (by simp [omitted])
    · rename_i he
      rw [not_not.mp he]
      exact neg _ _ (by simp [spare, last, G, tgt]) id id
    · exact cross (x₄ ⟨s, by assumption⟩) (y₃ c) (by simp [omitted])
    · rename_i he
      rw [not_not.mp he]
      exact neg _ _ (by simp [spare, last, H, tgt]) id id
  obtain ⟨w, hw, fw, gw, hw'⟩ := halve₃ (fun s => u (left s)) f g h L
  let d := v (src x₁)
  have dy : Signed false (d y) := hy.signed d fun a => neg _ _ (by simp [src]) id id
  have dz : Signed false (d z) := hz.signed d fun b => neg _ _ (by simp [src]) id id
  have dw : Signed false (d w) := by
    refine hw.signed d fun s => neg _ _ ?_ ?_ ?_
    all_goals unfold left; split <;> simp [src, spare, last, tgt, earlier, before, hit]
  have step (b : Bool × Bool) (hb : b ≠ (false, false)) (a : Bool) :
      ∃ k : Dual ℝ V, Signed a (k x) ∧ Signed b.1 (k y) ∧ Signed b.2 (k z) ∧ k w < 0 := by
    let B : Target := y₄ ⟨(a,b), by simp [hb]⟩
    have hB : B ≠ omitted := by simp [B, omitted, hb]
    refine ⟨v (last a b hb), cross x₁ B hB, hy.signed _ (fun i => cross (x₂ i) B hB),
      hz.signed _ (fun i => cross (x₃ i) B hB), ?_⟩
    refine hw.neg _ (fun s => ?_) ⟨(true,true,true), ?_⟩
    · by_cases he : left s = last a b hb
      · rw [he, diag]
      apply le_of_lt (neg _ _ he _ _)
      all_goals unfold left; split <;> simp [earlier, src, spare, last, tgt, before, hit]
    · apply neg
      all_goals simp [left, earlier, src, last, tgt, before, hit]
  obtain ⟨k, kx, ky, kz, kw⟩ := fourth d (diag (src x₁)) dy dz dw step
  exact orthogonal_rank (independent fun s => ⟨v (H s), R s⟩) (independent fun s => ⟨ev (u (left s)), L s⟩)
    fx fy fz fw gx gy gz gw h₁ h₂ h₃ hw' kx ky kz kw

open Manifold Bundle

theorem round_iff {X : Type} [MetricSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    [RiemannianBundle (fun x : X => TangentSpace (𝓡 3) x)] (hX : IsClosedRiemannian 3 X) :
    ¬ OccursOver X earlier ↔ Similar X (UnitSphere (EuclideanSpace ℝ (Fin 4))) := by
  constructor
  · intro hm
    apply (RoundTest.round_iff hX).mp
    rintro ⟨t, p, ht, hs⟩
    exact hm ⟨fun i => t i.val, fun i => p i.val, fun i j => ht i.val j.val,
      fun i j hij => hs i.val j.val (fun he => hij (Subtype.ext he))⟩
  · intro he h
    obtain ⟨u, v, hd, hp, hn⟩ := sphere_signs (he.ordersSubset Mark earlier h) miss
    have hr := rank hd hp hn
    simp at hr

end PhysicalMemory.RoundTest.Shorter
