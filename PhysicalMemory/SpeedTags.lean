module

public import PhysicalMemory.Speed
import PhysicalMemory.StoreBuffering

/-!
# Three values suffice for the speed test

As in `notes/SHORT.md`, U overwrites x with zero between successive
reads of two. The next two must have landed after that overwrite. This
identifies all three sources even though they have the same value.
-/

@[expose] public section

namespace PhysicalMemory.Speed

open Action

def compress (n : ℕ) : ℕ := if n = 1 then 1 else if n % 2 = 0 ∧ n ≠ 0 then 2 else 0

abbrev three : Program := { program with
  act := fun i => match program.act i with
  | .read r => read r
  | .write r n => write r (compress n) }

def answers (i : Fin 14) := compress (values i)

private theorem write_iff (i : Fin 14) (r : Bool) : three.IsWrite i r ↔ program.IsWrite i r := by
  unfold Program.IsWrite
  change (∃ n, (match program.act i with
    | .read x => read x | .write x a => write x (compress a)) = write r n) ↔ _
  cases program.act i <;> simp

private theorem read_iff (i : Fin 14) (r : Bool) : three.act i = read r ↔ program.act i = read r := by
  change (match program.act i with
    | .read x => read x | .write x a => write x (compress a)) = read r ↔ _
  cases program.act i <;> simp

variable {M : World}

private def tag (E : Execution three M) : Execution program M :=
  ⟨E.line, E.regLine, E.time, E.time_lt, fun r i j hi hj =>
    E.land_ne r i j ((write_iff i r).mpr hi) ((write_iff j r).mpr hj)⟩

private def erase (E : Execution program M) : Execution three M :=
  ⟨E.line, E.regLine, E.time, E.time_lt, fun r i j hi hj =>
    E.land_ne r i j ((write_iff i r).mp hi) ((write_iff j r).mp hj)⟩

private theorem erase_read {E : Execution program M} {r : Bool} {i : Fin 14} {v : ℕ}
    (h : E.Returns r i v) : (erase E).Returns r i (compress v) := by
  have wr (w : Fin 14) (hw : program.act w = write r v) : three.act w = write r (compress v) := by
    change (match program.act w with
      | .read x => read x | .write x a => write x (compress a)) = _
    rw [hw]
  rcases h with ⟨w,hw,hb,hn,hl⟩ | ⟨ho,h⟩
  · exact .inl ⟨w,wr w hw,hb,hn,fun u hu => hl u ((write_iff u r).mp hu)⟩
  refine .inr ⟨fun u hu => ho u ((write_iff u r).mp hu), ?_⟩
  rcases h with ⟨w,hw,hk,hl⟩ | ⟨rfl,hn⟩
  · exact .inl ⟨w,wr w hw,hk,fun u hu => hl u ((write_iff u r).mp hu)⟩
  · exact .inr ⟨rfl,fun u hu => hn u ((write_iff u r).mp hu)⟩

variable {E : Execution three M}

private theorem recover {r : Bool} {i : Fin 14} {v : ℕ} (h : E.Returns r i v) :
    ∃ n, (tag E).Returns r i n ∧ compress n = v := by
  obtain ⟨n,hn,-⟩ := (tag E).existsUnique_returns r i
  exact ⟨n, hn, (E.existsUnique_returns r i).unique (erase_read hn) h⟩

private theorem first (h : E.Returns false 2 0) : (tag E).Returns false 2 0 := by
  obtain ⟨n,hn,he⟩ := recover h
  by_cases h0 : n = 0
  · exact h0 ▸ hn
  obtain ⟨w,hw,hh⟩ := hn.exists_write h0
  have hb : program.Before 2 w := by
    fin_cases w <;> cases hw <;> first | exact absurd he (by decide) | unfold Program.Before; decide
  rcases hh with hb' | ⟨l,hl,hit⟩
  · exact False.elim ((not_lt_of_ge hb.2.le) hb'.2)
  have earlier := (M.arr_le_of_arr_le hl.le _).trans hit
  exact False.elim ((tag E).not_precedes_self _ ((M.arr_le_of_arr_le earlier _).trans_lt
    ((tag E).precedes_of_before hb)))

private structure Hit (E : Execution program M) (i w : Fin 14) : Prop where
  lo : 9 ≤ w
  hi : w ≤ 11
  remote : program.thread w = 2
  source : program.IsWrite w false
  known : E.Known false w i
  wins : ∀ u, program.IsWrite u false → program.Before u i → E.land false u ≤ E.land false w
  tag : ∀ n, program.act w = write false n → E.Returns false i n

private theorem hit {i : Fin 14} (hi : program.thread i = 1) (h : E.Returns false i 2) :
    ∃ w, Hit (tag E) i w := by
  obtain ⟨n,hn,he⟩ := recover h
  have bounds (w : Fin 14) (hw : program.act w = write false n) :
      9 ≤ w ∧ w ≤ 11 ∧ program.thread w = 2 := by
    fin_cases w <;> cases hw <;> first | exact absurd he (by decide) | decide
  have ret := hn
  rcases hn with ⟨w, hw, hb, -⟩ | ⟨ho, ⟨w, hw, hk, hl⟩ | ⟨h0,-⟩⟩
  · have ht := (bounds w hw).2.2
    rw [hb.1,hi] at ht
    cases ht
  · obtain ⟨lo,up,ht⟩ := bounds w hw
    refine ⟨w, lo, up, ht, ⟨_,hw⟩, hk, fun u hu hb => hl u hu (ho _ hu hb), fun v hv => ?_⟩
    exact (Action.write.inj (hw.symm.trans hv)).2 ▸ ret
  · subst n
    cases he

private theorem next_hit {F : Execution program M} {i j a b : Fin 14}
    (ha : Hit F i a) (hb : Hit F j b) (u : Fin 14) (hu : program.IsWrite u false)
    (h₁ : program.Before i u) (h₂ : program.Before u j) (hne : a ≠ u) : a < b := by
  obtain ⟨l,hl,ht⟩ := ha.known
  have h : F.land false a < F.land false u := by
    have le : F.land false a ≤ F.land false u := by
      rw [hl, ← M.arr_self (F.regLine false) l]
      exact (M.arr_le_of_arr_le ht _).trans (M.arr_le_of_arr_le (F.precedes_of_before h₁).le _)
    exact lt_of_le_of_ne le fun eq => F.land_ne false a u ha.source hu hne l hl (eq.symm.trans hl)
  have lt := h.trans_le (hb.wins _ hu h₂)
  by_contra! hba
  rcases hba.eq_or_lt with e | e
  · subst b; exact lt_irrefl _ lt
  exact lt.not_ge (M.arr_le_of_arr_le (F.precedes_of_before ⟨hb.remote.trans ha.remote.symm, e⟩).le _)

private theorem one {r : Bool} {i : Fin 14} (h : E.Returns r i 1) : (tag E).Returns r i 1 := by
  obtain ⟨n,hn,he⟩ := recover h
  have hn' : n = 1 := by
    unfold compress at he
    split_ifs at he <;> first | assumption | contradiction
  exact hn' ▸ hn

/-- The tagged and three-valued tests agree in every world. -/
theorem three_iff (M : World) : Possible M three answers ↔ Possible M program values := by
  constructor
  · rintro ⟨E,hr⟩
    obtain ⟨a, ha⟩ := hit (i := 3) rfl (hr 3 false rfl)
    obtain ⟨b, hb⟩ := hit (i := 5) rfl (hr 5 false rfl)
    obtain ⟨c, hc⟩ := hit (i := 7) rfl (hr 7 false rfl)
    have ab := next_hit ha hb 4 ⟨3,rfl⟩ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩
      (ne_of_gt (lt_of_lt_of_le (by decide) ha.lo))
    have bc := next_hit hb hc 6 ⟨5,rfl⟩ ⟨rfl, by decide⟩ ⟨rfl, by decide⟩
      (ne_of_gt (lt_of_lt_of_le (by decide) hb.lo))
    have lower := ha.lo
    have upper := hc.hi
    obtain rfl : a = 9 := by omega
    obtain rfl : b = 10 := by omega
    obtain rfl : c = 11 := by omega
    refine ⟨tag E, fun i r hi => ?_⟩
    fin_cases i <;> cases hi
    exacts [first (hr 2 false rfl), ha.tag 2 rfl, hb.tag 4 rfl, hc.tag 6 rfl,
      one (hr 8 false rfl), one (hr 13 true rfl)]
  · rintro ⟨E,hr⟩
    exact ⟨erase E, fun i r hi => erase_read (hr i r ((read_iff i r).mp hi))⟩

end PhysicalMemory.Speed
