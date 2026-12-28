module

public import PhysicalMemory.Independent

/-!
# Orders built by sequential and parallel composition

A finite partial order is built from single elements by sequential and parallel composition if and only if it does not
contain the order N. In our terms, these are the orders in which a task has an effect elsewhere only after it is
finished. The histories of this kind obey all laws of the memory paper except law V.
-/

@[expose] public section

namespace PhysicalMemory

open Set

variable {E : Type*} {r : E → E → Prop}

/-- The restriction of `r` to the set is built from single elements by sequential and parallel composition. -/
inductive Composed (r : E → E → Prop) : Set E → Prop
  | empty : Composed r ∅
  | single (e : E) : Composed r {e}
  | parallel (A B : Set E) : Composed r A → Composed r B → (∀ a ∈ A, ∀ b ∈ B, ¬ r a b ∧ ¬ r b a) → Composed r (A ∪ B)
  | sequential (A B : Set E) : Composed r A → Composed r B → (∀ a ∈ A, ∀ b ∈ B, r a b) → Composed r (A ∪ B)

/-- The set has no four elements with `a < c`, `b < c`, `b < d` and no other relations. -/
def NFreeOn (r : E → E → Prop) (S : Set E) : Prop := ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, r a c → r b c → r b d →
  ¬ r a b → ¬ r b a → ¬ r a d → ¬ r d a → ¬ r c d → ¬ r d c → False

theorem NFreeOn.mono {S T : Set E} (h : NFreeOn r T) (hST : S ⊆ T) : NFreeOn r S := fun a ha b hb c hc d hd =>
  h a (hST ha) b (hST hb) c (hST hc) d (hST hd)

namespace Composed

/-- The order N cannot be divided into two parts without relations, or with all relations. -/
theorem nFreeOn {S : Set E} (h : Composed r S) (hirr : ∀ e, ¬ r e e) : NFreeOn r S := by
  induction h with
  | empty => exact fun a ha => ha.elim
  | single e => rintro a rfl b rfl c rfl d - h; exact absurd h (hirr _)
  | parallel A B _ _ hAB h1 h2 =>
    intro a ha b hb c hc d hd hac hbc hbd hab hba had hda hcd hdc
    have key : ∀ {x y}, r x y → x ∈ A ∪ B → y ∈ A ∪ B → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
      rintro x y h (hx | hx) (hy | hy)
      exacts [.inl ⟨hx, hy⟩, absurd h (hAB x hx y hy).1, absurd h (hAB y hy x hx).2, .inr ⟨hx, hy⟩]
    have key' : ∀ {x}, x ∈ A → x ∈ B → ∀ y ∈ A ∪ B, ¬ r x y ∧ ¬ r y x := by
      rintro x hx hx' y (hy | hy)
      exacts [(hAB y hy x hx').symm, hAB x hx y hy]
    rcases key hac ha hc with ⟨a1, c1⟩ | ⟨a1, c1⟩ <;> rcases key hbc hb hc with ⟨b1, c2⟩ | ⟨b1, c2⟩ <;>
      rcases key hbd hb hd with ⟨b2, d1⟩ | ⟨b2, d1⟩ <;> first
      | exact h1 a a1 b b1 c c1 d d1 hac hbc hbd hab hba had hda hcd hdc
      | exact h2 a a1 b b1 c c1 d d1 hac hbc hbd hab hba had hda hcd hdc
      | exact (key' c1 c2 a ha).2 hac
      | exact (key' c2 c1 a ha).2 hac
      | exact (key' b1 b2 d hd).1 hbd
      | exact (key' b2 b1 d hd).1 hbd
  | sequential A B _ _ hAB h1 h2 =>
    intro a ha b hb c hc d hd hac hbc hbd hab hba had hda hcd hdc
    have key : ∀ {x y}, ¬ r x y → ¬ r y x → x ∈ A ∪ B → y ∈ A ∪ B → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
      rintro x y h h' (hx | hx) (hy | hy)
      exacts [.inl ⟨hx, hy⟩, absurd (hAB x hx y hy) h, absurd (hAB y hy x hx) h', .inr ⟨hx, hy⟩]
    have key' : ∀ {x}, x ∈ A → x ∈ B → False := fun h h' => hirr _ (hAB _ h _ h')
    rcases key hab hba ha hb with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases key had hda ha hd with ⟨a2, d1⟩ | ⟨a2, d1⟩ <;>
      rcases key hcd hdc hc hd with ⟨c1, d2⟩ | ⟨c1, d2⟩ <;> first
      | exact h1 a a1 b b1 c c1 d d1 hac hbc hbd hab hba had hda hcd hdc
      | exact h2 a a1 b b1 c c1 d d1 hac hbc hbd hab hba had hda hcd hdc
      | exact key' a1 a2
      | exact key' a2 a1
      | exact key' d1 d2
      | exact key' d2 d1

theorem subset {S : Set E} (h : Composed r S) (T : Set E) : Composed r (S ∩ T) := by
  induction h with
  | empty => rw [empty_inter]; exact .empty
  | single e =>
    by_cases he : e ∈ T
    · rw [singleton_inter_of_mem he]; exact .single e
    · rw [singleton_inter_eq_empty.2 he]; exact .empty
  | parallel A B _ _ hAB h1 h2 =>
    rw [union_inter_distrib_right]
    exact .parallel _ _ h1 h2 fun a ha b hb => hAB a ha.1 b hb.1
  | sequential A B _ _ hAB h1 h2 =>
    rw [union_inter_distrib_right]
    exact .sequential _ _ h1 h2 fun a ha b hb => hAB a ha.1 b hb.1

theorem of_subset {S T : Set E} (h : Composed r S) (hT : T ⊆ S) : Composed r T := by
  simpa [inter_eq_right.2 hT] using h.subset T

/-- If the elements of `S` below `m` have no relation to the others, `m` can be added to `S`. -/
theorem insert_of_split {S : Set E} (h : Composed r S) {m : E} (hm : ∀ a ∈ S, ¬ r m a)
    (hS : ∀ a ∈ S, ∀ b ∈ S, r a m → ¬ r b m → ¬ r a b ∧ ¬ r b a) : Composed r (insert m S) := by
  have h1 : insert m S = ((S ∩ {a | r a m}) ∪ {m}) ∪ (S ∩ {a | ¬ r a m}) := by
    ext x; simp only [mem_insert_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]; tauto
  rw [h1]
  refine .parallel _ _ (.sequential _ _ (h.subset _) (.single m) ?_) (h.subset _) ?_
  · rintro a ⟨-, ha⟩ b rfl; exact ha
  · rintro a (⟨ha, ha'⟩ | rfl) b ⟨hb, hb'⟩
    · exact hS a ha b hb ha' hb'
    · exact ⟨hm b hb, hb'⟩

/-- A maximal element can be added, if this does not produce the order N. -/
theorem insert_maximal (htr : ∀ a b c, r a b → r b c → r a c) {S : Set E} (h : Composed r S) {m : E}
    (hm : ∀ a ∈ S, ¬ r m a) (hN : NFreeOn r (insert m S)) : Composed r (insert m S) := by
  induction h with
  | empty => rw [insert_empty_eq]; exact .single m
  | single e =>
    refine insert_of_split (.single e) hm ?_
    rintro a rfl b rfl h h'; exact absurd h h'
  | parallel A B hA hB hAB h1 h2 =>
    have hmA : ∀ a ∈ A, ¬ r m a := fun a ha => hm a (.inl ha)
    have hmB : ∀ a ∈ B, ¬ r m a := fun a ha => hm a (.inr ha)
    by_cases hA' : ∃ a ∈ A, r a m
    · by_cases hB' : ∃ b ∈ B, r b m
      · -- an element above one below `m`, and not below `m`, gives the order N with an element of the other part
        refine insert_of_split (.parallel A B hA hB hAB) hm fun x hx y hy hxm hym => ⟨fun hxy => ?_, fun hyx =>
          hym (htr _ _ _ hyx hxm)⟩
        have hbad : ∀ z ∈ A ∪ B, r z m → (¬ r z x ∧ ¬ r x z) → (¬ r z y ∧ ¬ r y z) → False := fun z hz hzm h h' =>
          hN z (.inr hz) x (.inr hx) m (.inl rfl) y (.inr hy) hzm hxm hxy h.1 h.2 h'.1 h'.2 (hm y hy) hym
        obtain ⟨a, ha, ham⟩ := hA'
        obtain ⟨b, hb, hbm⟩ := hB'
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hbad b (.inr hb) hbm (hAB x hx b hb).symm (hAB y hy b hb).symm
        · exact (hAB x hx y hy).1 hxy
        · exact (hAB y hy x hx).2 hxy
        · exact hbad a (.inl ha) ham (hAB a ha x hx) (hAB a ha y hy)
      · push Not at hB'
        rw [← insert_union]
        refine .parallel _ _ (h1 hmA (hN.mono (insert_subset_insert subset_union_left))) hB ?_
        rintro a (rfl | ha) b hb
        exacts [⟨hmB b hb, hB' b hb⟩, hAB a ha b hb]
    · push Not at hA'
      rw [← union_insert]
      refine .parallel _ _ hA (h2 hmB (hN.mono (insert_subset_insert subset_union_right))) ?_
      rintro a ha b (rfl | hb)
      exacts [⟨hA' a ha, hmA a ha⟩, hAB a ha b hb]
  | sequential A B hA hB hAB h1 h2 =>
    have hmB : ∀ a ∈ B, ¬ r m a := fun a ha => hm a (.inr ha)
    by_cases hA' : ∀ a ∈ A, r a m
    · rw [← union_insert]
      refine .sequential _ _ hA (h2 hmB (hN.mono (insert_subset_insert subset_union_right))) ?_
      rintro a ha b (rfl | hb)
      exacts [hA' a ha, hAB a ha b hb]
    · push Not at hA'
      obtain ⟨x, hx, hxm⟩ := hA'
      have hBm : ∀ b ∈ B, ¬ r b m := fun b hb h => hxm (htr _ _ _ (hAB x hx b hb) h)
      rcases B.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
      · rw [union_empty]
        exact h1 (fun a ha => hm a (.inl ha)) (hN.mono (insert_subset_insert subset_union_left))
      -- the elements below `m` are below all others
      have key : ∀ a ∈ A, r a m → ∀ b ∈ A, ¬ r b m → r a b := fun a ha ham b hb hbm => by
        by_contra hab
        exact hN b (.inr (.inl hb)) a (.inr (.inl ha)) y (.inr (.inr hy)) m (.inl rfl) (hAB b hb y hy) (hAB a ha y hy)
          ham (fun h => hbm (htr _ _ _ h ham)) hab hbm (hm b (.inl hb)) (hBm y hy) (hmB y hy)
      have hS : Composed r (A ∪ B) := .sequential A B hA hB hAB
      have h3 : insert m (A ∪ B) = ((A ∪ B) ∩ {a | r a m}) ∪ (((A ∪ B) ∩ {a | ¬ r a m}) ∪ {m}) := by
        ext x; simp only [mem_insert_iff, mem_union, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]; tauto
      rw [h3]
      refine .sequential _ _ (hS.subset _) (.parallel _ _ (hS.subset _) (.single m) ?_) ?_
      · rintro b ⟨hb, hbm⟩ _ rfl; exact ⟨hbm, hm b hb⟩
      · rintro a ⟨ha | ha, ham⟩ b (⟨hb | hb, hbm⟩ | rfl)
        exacts [key a ha ham b hb hbm, hAB a ha b hb, ham, absurd ham (hBm a ha), absurd ham (hBm a ha), ham]

end Composed

/-- A finite partial order is built by sequential and parallel composition if and only if it does not contain N. -/
theorem composed_iff_nFreeOn (hirr : ∀ e, ¬ r e e) (htr : ∀ a b c, r a b → r b c → r a c) {S : Set E}
    (hS : S.Finite) : Composed r S ↔ NFreeOn r S := by
  refine ⟨fun h => h.nFreeOn hirr, fun h => ?_⟩
  suffices H : ∀ n, ∀ S : Set E, S.Finite → S.ncard = n → NFreeOn r S → Composed r S from H _ S hS rfl h
  intro n
  induction n with
  | zero => intro S hS hn _; rw [(ncard_eq_zero hS).1 hn]; exact .empty
  | succ n ih =>
    intro S hS hn hN
    have hne : S.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    have : IsStrictOrder E r := { irrefl := hirr, trans := htr }
    let _ : PartialOrder E := partialOrderOfSO r
    obtain ⟨m, hm⟩ := hS.exists_maximal hne
    have hins : insert m (S \ {m}) = S := by rw [insert_sdiff_singleton, insert_eq_of_mem hm.1]
    rw [← hins]
    have hc := ih _ hS.sdiff (by rw [ncard_sdiff_singleton_of_mem hm.1, hn]; rfl) (hN.mono sdiff_subset)
    exact hc.insert_maximal htr (fun a ha h => hm.not_gt ha.1 h) (by rwa [hins])

/-- The histories in which `<` is a partial order built by sequential and parallel composition obey all laws except
law V. -/
theorem composed_laws : let 𝓗 : Set History := {H | H ∈ Posets ∧ Composed H.lt univ}
    𝓗.Nonempty ∧ LawOrder 𝓗 ∧ LawRestriction 𝓗 ∧ LawJointEmbedding 𝓗 ∧ LawDuplication 𝓗 ∧ LawUnboundedness 𝓗 ∧
      ¬ LawInterpolation 𝓗 := by
  have h : {H : History | H ∈ Posets ∧ Composed H.lt univ} = {H | H ∈ Posets ∧ H.NFree} := by
    ext H
    refine and_congr_right fun hH => (composed_iff_nFreeOn H.irrefl hH (toFinite _)).trans ?_
    exact ⟨fun h a b c d => h a trivial b trivial c trivial d trivial, fun h a _ b _ c _ d _ => h a b c d⟩
  intro 𝓗
  rw [show 𝓗 = _ from h]
  exact nFree_laws

end PhysicalMemory
