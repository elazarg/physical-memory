module

public import PhysicalMemory.RelayPattern
public import PhysicalMemory.RelayBound

/-!
# Necessity of the rational echo comparison

The first path advances strictly beyond each physical echo, and the
other stays strictly before it. The two paths end at the same event.
Their intermediate order within each chain is irrelevant here.
-/

@[expose] public section

namespace PhysicalMemory.Relay

open Speed

variable {K : ℝ} {a b : ℕ}

private theorem mono (hk : 1 < K) (x y : Fin 3) : StrictMono (arrive K x y) := by
  intro s t h
  unfold arrive
  split_ifs
  · exact h
  · exact add_lt_add_left h _
  · exact mul_lt_mul_of_pos_left h (zero_lt_one.trans hk)

private theorem lower {n : ℕ} (f : ℝ → ℝ) (hf : StrictMono f) (x : Fin (n+1) → ℝ)
    (h : ∀ i : Fin n, f (x i.castSucc) < x i.succ) {s : ℝ} (hs : s < x 0) :
    f^[n] s < x (Fin.last n) := by
  suffices ∀ i : Fin (n+1), f^[i.val] s < x i from this (Fin.last n)
  intro i
  induction i using Fin.induction with
  | zero => exact hs
  | succ i ih =>
    rw [Fin.val_succ, Function.iterate_succ_apply']
    exact (hf ih).trans (h i)

private theorem upper {n : ℕ} (f : ℝ → ℝ) (hf : StrictMono f) (x : Fin (n+1) → ℝ)
    (h : ∀ i : Fin n, x i.succ < f (x i.castSucc)) :
    x (Fin.last n) ≤ f^[n] (x 0) := by
  suffices ∀ i : Fin (n+1), x i ≤ f^[i.val] (x 0) from this (Fin.last n)
  intro i
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Fin.val_succ, Function.iterate_succ_apply']
    exact (h i).le.trans (hf.monotone ih)

theorem necessary (hab : b < a) (hk : 1 < K) (ho : Occurs (pattern a b) (world hk)) :
    (a : ℝ) < K * b := by
  obtain ⟨O⟩ := ho
  let L : Fin 3 → Fin 3 := O.line
  let t : Event a b → ℝ := fun e => O.time e
  let x := L 0
  let u := L 1
  let v := L 2
  have reaches (e f : Event a b) (i : Edge a) (h : hit i = (e,f)) :
      arrive K (L (chain e)) (L (chain f)) (t e) < t f :=
    (WithTop.coe_lt_coe (α := Clock)).mp (O.reaches e f ⟨i,h⟩)
  have misses (e f : Event a b) (i : Edge b) (h : miss i = (e,f)) :
      t f < arrive K (L (chain e)) (L (chain f)) (t e) :=
    (WithTop.coe_lt_coe (α := Clock)).mp (O.misses e f ⟨i,h⟩)
  have inc (y : Fin 3) : StrictMono (echo K x y) :=
    (mono hk y x).comp (mono hk x y)
  -- The first route passes V once, then U a times.
  have first : echo K x v (t (start 0)) < t (finish 0) :=
    (mono hk v x (reaches (start 0) (mirror false) (none,false) rfl)).trans
      (reaches (mirror false) (finish 0) (none,true) rfl)
  have up (i : Fin a) : echo K x u (t (finish i.castSucc)) < t (finish i.succ) :=
    (mono hk u x (reaches (finish i.castSucc) (early i) (some i,false) rfl)).trans
      (reaches (early i) (finish i.succ) (some i,true) rfl)
  have lo := lower (echo K x u) (inc u) (fun i => t (finish i)) up first
  -- The second route visits U b times before V.
  have down (i : Fin b) : t (start i.succ) < echo K x u (t (start i.castSucc)) :=
    (misses (late i) (start i.succ) (some i,true) rfl).trans
      (mono hk u x (misses (start i.castSucc) (late i) (some i,false) rfl))
  have hi := upper (echo K x u) (inc u) (fun i => t (start i)) down
  have last : t (finish (Fin.last a)) < echo K x v (t (start (Fin.last b))) :=
    (misses (mirror true) (finish (Fin.last a)) (none,true) rfl).trans
      (mono hk v x (misses (start (Fin.last b)) (mirror true) (none,false) rfl))
  have hs : 0 < t (start 0) := (O.time (start 0)).property
  exact relay_bound hab hk hs x u v ((lo.trans last).trans_le ((inc v).monotone hi))

end PhysicalMemory.Relay
