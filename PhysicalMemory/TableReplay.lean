module

public import PhysicalMemory.FixedRead
public import PhysicalMemory.ProbeTimes
public import Mathlib.Data.Fintype.EquivFin

/-!
# Reading an identified write in two tables

Sort a finite set of probes by issue time and give every write its own
positive tag. A read of another thread's tag in the second table forces
every earlier local write to have entered the view.
-/

@[expose] public section

namespace PhysicalMemory.Fixed

variable {I R : Type} {D E : Table I R} {S : Set (Probe I R)}

def Writes (S : Set (Probe I R)) (r w : Probe I R) : Prop :=
  w ∈ S ∧ w.wr = true ∧ w.x = r.x

def Last (S : Set (Probe I R)) (m : Probe I R → ℝ) (r w : Probe I R) : Prop :=
  Writes S r w ∧ m w ≤ m r ∧ ∀ p, Writes S r p → m p ≤ m r → m p ≤ m w

def Clear (S : Set (Probe I R)) (t m : Probe I R → ℝ) (r : Probe I R) : Prop :=
  ∀ p, Writes S r p → p.i = r.i → t p < t r → m p ≤ m r

noncomputable def view (D : Table I R) (t : Probe I R → ℝ) (p : Probe I R) : ℝ := t p + p.shift D

structure Replay (D E : Table I R) (S : Set (Probe I R)) (t u : Probe I R → ℝ) : Prop where
  issue : ∀ p ∈ S, ∀ q ∈ S, p.i = q.i → t p < t q → u p < u q
  unique : ∀ p ∈ S, ∀ q ∈ S, p.wr = true → q.wr = true → p.x = q.x → p ≠ q →
    view E u p ≠ view E u q
  reads : ∀ r ∈ S, r.wr = false → Clear S t (view D t) r →
    ((∀ p, Writes S r p → view D t r < view D t p) ∧
      (∀ p, Writes S r p → view E u r < view E u p)) ∨
    ∃ w, Last S (view D t) r w ∧
      (w.i ≠ r.i → Last S (view E u) r w ∧ Clear S t (view E u) r)

variable [Finite I] [Finite R]

theorem Includes.replay (inc : Includes D E) (hs : S.Finite) (t : Probe I R → ℝ)
    (ht : Set.InjOn t S) (hm : Set.InjOn (view D t) S) :
    ∃ u, Replay D E S t u := by
  classical
  let := hs.fintype
  let num := Fintype.equivFin S
  let ord := LinearOrder.lift' (fun p : S => t p) ht.injective
  let C : Code I R := {
    Op := S, order := ord, finite := inferInstanceAs (Finite S)
    thread := fun p => p.val.i, reg := fun p => p.val.x, write := fun p => p.val.wr
    tag := fun p => (num p).val + 1 }
  have tags : C.Tagged := by
    exact ⟨fun _ _ => Nat.succ_ne_zero _, fun _ _ _ _ h =>
      num.injective (Fin.ext (Nat.succ.inj h))⟩
  let s : C.Op → ℝ := fun p : S => t p
  have valid : C.Valid D s := by
    exact ⟨fun _ _ _ h => h, fun i j _ _ _ h he => h (hm.injective he)⟩
  obtain ⟨v, hv⟩ := C.exists_produces valid
  obtain ⟨s', valid', hv'⟩ := inc C tags s v valid hv
  let u (p : Probe I R) := if h : p ∈ S then s' (⟨p,h⟩ : S) else 0
  have eu (p : S) : u p = s' p := dite_eq_left p.property
  have ev (p : S) : view E u p = C.mark E s' p := by rw [view, eu]; rfl
  refine ⟨u, ?_, ?_, ?_⟩
  · intro p hp q hq hi hlt
    rw [eu ⟨p,hp⟩, eu ⟨q,hq⟩]
    exact valid'.ordered (⟨p,hp⟩ : S) (⟨q,hq⟩ : S) hi hlt
  · intro p hp q hq wp wq hx hn
    rw [ev ⟨p,hp⟩, ev ⟨q,hq⟩]
    exact valid'.distinct (⟨p,hp⟩ : S) (⟨q,hq⟩ : S) wp wq hx (fun he => hn (congrArg Subtype.val he))
  intro r hr hread clear
  let a : S := ⟨r,hr⟩
  have wr (p : S) : C.program.IsWrite p (C.reg a) ↔ Writes S r p :=
    C.isWrite.trans ⟨fun h => ⟨p.property, h⟩, fun h => h.2⟩
  have hd := hv a hread
  have he := hv' a hread
  rcases hd with ⟨w, hw, hb, hn, -⟩ | ⟨-, ⟨w, hw, hk, hmax⟩ | ⟨h0, hnone⟩⟩
  · exact False.elim (hn (clear _ ((wr w).mp ⟨_,hw⟩) hb.1 hb.2))
  · change S at w
    have wtag := (C.write_iff.mp hw)
    refine .inr ⟨w, ⟨(wr w).mp ⟨_,hw⟩, hk, fun p hp => hmax (⟨p,hp.1⟩ : S)
      ((wr _).mpr hp)⟩, ?_⟩
    intro other
    have only (j : C.Op) (hj : C.program.act j = .write (C.reg a) (v a)) : j = w :=
      tags.2 j w (C.write_iff.mp hj).1 wtag.1 ((C.write_iff.mp hj).2.2.trans wtag.2.2.symm)
    rcases he with ⟨j,hj,hb,-⟩ | ⟨ho, ⟨j,hj,hk',hmax'⟩ | ⟨h0,-⟩⟩
    · exact False.elim (other (show C.thread w = C.thread a by rw [← only j hj]; exact hb.1))
    · have hjw := only j hj
      subst j
      refine ⟨⟨(wr _).mp ⟨_,hw⟩, ?_, ?_⟩, ?_⟩
      · rw [ev w, ev a]; exact hk'
      · intro p hp hp'
        rw [ev ⟨p,hp.1⟩, ev a] at hp'
        rw [ev ⟨p,hp.1⟩, ev w]
        exact hmax' (⟨p,hp.1⟩ : S) ((wr _).mpr hp) hp'
      · intro p hp hi hlt
        rw [ev ⟨p,hp.1⟩, ev a]
        exact ho (⟨p,hp.1⟩ : S) ((wr _).mpr hp) ⟨hi,hlt⟩
    · exact False.elim (tags.1 w wtag.1 (wtag.2.2.trans h0))
  · have no (j : C.Op) (hj : C.program.act j = .write (C.reg a) (v a)) : False :=
      tags.1 j (C.write_iff.mp hj).1 ((C.write_iff.mp hj).2.2.trans h0)
    refine .inl ⟨fun p hp => lt_of_not_ge (hnone (⟨p,hp.1⟩ : S) ((wr _).mpr hp)), ?_⟩
    rcases he with ⟨j,hj,-⟩ | ⟨-, ⟨j,hj,-⟩ | ⟨-,hn⟩⟩
    · exact False.elim (no _ hj)
    · exact False.elim (no _ hj)
    · intro p hp
      rw [ev ⟨p,hp.1⟩, ev a]
      exact lt_of_not_ge (hn (⟨p,hp.1⟩ : S) ((wr _).mpr hp))

end PhysicalMemory.Fixed
