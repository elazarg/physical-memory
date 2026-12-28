module

public import PhysicalMemory.NineWrites
public import PhysicalMemory.ClockShift

/-!
# Tree representation of finite metric configurations

A rooted tree is described by the sets of labels below its vertices.
Two such sets are nested or disjoint, and the length of an edge is the
difference of the depths at its ends. Edges of length zero allow a label
at an internal vertex and several labels at the same site.

The four-point criterion in `notes/SPACES.md` is proved here by rooting
at a site and reconstructing all the common ancestors at once.
-/

@[expose] public section

namespace PhysicalMemory.TreeMetric

open Set

/-- Finite rooted tree in terms of its clusters of leaves. The parent of
a non-root cluster is its smallest strict superset among the nodes.
The least cluster containing two leaves is their deepest common ancestor. -/
structure Tree (I : Type) [Finite I] where
  nodes : Set (Set I)
  root : univ ∈ nodes
  leaf : ∀ i, {i} ∈ nodes
  inhabited : ∀ S ∈ nodes, S.Nonempty ∨ S = univ
  nested : ∀ S ∈ nodes, ∀ T ∈ nodes, ∀ i ∈ S, i ∈ T → S ⊆ T ∨ T ⊆ S
  depth : Set I → ℝ
  root_depth : depth univ = 0
  deeper : ∀ S ∈ nodes, ∀ T ∈ nodes, S ⊆ T → depth T ≤ depth S
  ancestor : I → I → Set I
  node : ∀ i j, ancestor i j ∈ nodes
  left : ∀ i j, i ∈ ancestor i j
  right : ∀ i j, j ∈ ancestor i j
  least : ∀ i j, ∀ S ∈ nodes, i ∈ S → j ∈ S → ancestor i j ⊆ S

variable {I X : Type} [Finite I] [MetricSpace X]

theorem Tree.finite (T : Tree I) : T.nodes.Finite := Set.toFinite _

/-- Every non-root node has a unique parent. The edge from it to S
has nonnegative length `T.depth S - T.depth U` by `Tree.deeper`. -/
theorem Tree.parent_exists (T : Tree I) {S : Set I} (hs : S ∈ T.nodes) (h : S ≠ univ) :
    ∃! U, U ∈ T.nodes ∧ S ⊂ U ∧ ∀ V ∈ T.nodes, S ⊂ V → U ⊆ V := by
  let above := {U | U ∈ T.nodes ∧ S ⊂ U}
  have ha : above.Nonempty := ⟨univ,T.root,ssubset_univ_iff.mpr h⟩
  obtain ⟨U, ⟨hu, hsu⟩, hmin⟩ := (Set.toFinite above).exists_minimal ha
  obtain ⟨i,hi⟩ := (T.inhabited S hs).resolve_right h
  have hp (V : Set I) (hv : V ∈ T.nodes) (hsv : S ⊂ V) : U ⊆ V := by
    rcases T.nested U hu V hv i (hsu.1 hi) (hsv.1 hi) with h | h
    · exact h
    · exact hmin ⟨hv,hsv⟩ h
  refine ⟨U,⟨hu,hsu,hp⟩,?_⟩
  rintro V ⟨hv,hsv,hp'⟩
  exact Subset.antisymm (hp' _ hu hsu) (hp _ hv hsv)

/-- The path goes up to the common ancestor and back down. -/
noncomputable def Tree.distance (T : Tree I) (i j : I) : ℝ :=
  T.depth {i} + T.depth {j} - 2 * T.depth (T.ancestor i j)

def Representable (f : I → X) : Prop :=
  ∃ T : Tree I, ∀ i j, dist (f i) (f j) = T.distance i j

private theorem Tree.shared (T : Tree I) (i j k : I) :
    min (T.depth (T.ancestor i k)) (T.depth (T.ancestor j k)) ≤
      T.depth (T.ancestor i j) := by
  rcases T.nested _ (T.node i k) _ (T.node j k) k (T.right i k) (T.right j k) with h | h
  · exact (min_le_right _ _).trans (T.deeper _ (T.node i j) _ (T.node j k)
      (T.least _ _ _ (T.node j k) (h (T.left i k)) (T.left j k)))
  · exact (min_le_left _ _).trans (T.deeper _ (T.node i j) _ (T.node i k)
      (T.least _ _ _ (T.node i k) (T.left i k) (h (T.left j k))))

private theorem Tree.ancestor_comm (T : Tree I) (i j : I) : T.ancestor i j = T.ancestor j i :=
  Subset.antisymm (T.least _ _ _ (T.node j i) (T.right j i) (T.left j i))
    (T.least _ _ _ (T.node i j) (T.right i j) (T.left i j))

private theorem sums {a b c d e f : ℝ}
    (h₁ : min c e ≤ a) (h₂ : min d f ≤ a) (h₃ : min c d ≤ b) (h₄ : min e f ≤ b) :
    c + f ≤ a + b ∨ d + e ≤ a + b := by
  by_contra! h
  rcases min_le_iff.mp h₁ with h₁ | h₁ <;> rcases min_le_iff.mp h₂ with h₂ | h₂ <;>
    rcases min_le_iff.mp h₃ with h₃ | h₃ <;> rcases min_le_iff.mp h₄ with h₄ | h₄ <;> linarith

theorem Tree.four_point (T : Tree I) (p q r s : I) :
    T.distance p q + T.distance r s ≤
    max (T.distance p r + T.distance q s) (T.distance p s + T.distance q r) := by
  have h₃ := T.shared r s p
  have h₄ := T.shared r s q
  rw [T.ancestor_comm r p, T.ancestor_comm s p] at h₃
  rw [T.ancestor_comm r q, T.ancestor_comm s q] at h₄
  unfold Tree.distance
  rw [le_max_iff]
  rcases sums (T.shared p q r) (T.shared p q s) h₃ h₄ with h | h
  · left; linarith
  · right; linarith

/-! Build a hierarchy from the lengths g of the shared initial parts
of the paths from the root. -/

structure Common (I : Type) where
  g : I → I → ℝ
  nonneg : ∀ i j, 0 ≤ g i j
  symm : ∀ i j, g i j = g j i
  branch : ∀ i j k, min (g i k) (g j k) ≤ g i j

namespace Common

variable {I : Type} (c : Common I)

private theorem self (i j : I) : c.g i j ≤ c.g i i := by
  simpa using c.branch i i j

/-- A cluster containing two different leaves contains every leaf
sharing at least as much of the first leaf's path. -/
private def Node (S : Set I) : Prop :=
  (S.Nonempty ∨ S = univ) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k, c.g i j ≤ c.g i k → k ∈ S

private theorem single (i : I) : c.Node {i} := by
  refine ⟨.inl ⟨i, rfl⟩, ?_⟩
  rintro _ rfl _ rfl h
  exact (h rfl).elim

private theorem nested (S T : Set I) (hs : c.Node S) (ht : c.Node T)
    (i : I) (hi : i ∈ S) (hi' : i ∈ T) : S ⊆ T ∨ T ⊆ S := by
  by_cases h : S ⊆ T
  · exact .inl h
  obtain ⟨j,hj,hj'⟩ := Set.not_subset.mp h
  right
  intro k hk
  by_cases he : i = k
  · exact he ▸ hi
  have hij : i ≠ j := fun h => hj' (h ▸ hi')
  rcases le_total (c.g i j) (c.g i k) with h | h
  · exact hs.2 i hi j hj hij k h
  · exact False.elim (hj' (ht.2 i hi' k hk he j h))

private noncomputable def cluster (i j : I) : Set I := by
  classical
  exact if i = j then {i} else {k | c.g i j ≤ c.g i k}

private theorem contains (i j : I) : i ∈ c.cluster i j ∧ j ∈ c.cluster i j := by
  classical
  unfold cluster
  split
  · subst j; exact ⟨rfl, rfl⟩
  · exact ⟨c.self i j, le_refl (c.g i j)⟩

private theorem bound (i j : I) {u v : I} (hu : u ∈ c.cluster i j) (hv : v ∈ c.cluster i j) :
    c.g i j ≤ c.g u v := by
  classical
  by_cases he : i = j
  · subst j
    simp [cluster] at hu hv
    rw [hu, hv]
  · simp only [cluster, ite_eq_right he, mem_ofPred_eq] at hu hv
    have hs := c.branch u v i
    rw [c.symm u i, c.symm v i] at hs
    exact (le_min hu hv).trans hs

private theorem node (i j : I) : c.Node (c.cluster i j) := by
  classical
  by_cases he : i = j
  · simpa [cluster, he] using c.single i
  refine ⟨.inl ⟨_, (c.contains i j).1⟩, ?_⟩
  intro u hu v hv _ k hk
  have h := (c.bound i j hu hv).trans hk
  simp only [cluster, ite_eq_right he, mem_ofPred_eq] at hu ⊢
  rw [c.symm u k] at h
  exact (le_min hu h).trans (c.branch i k u)

private theorem least (i j : I) {S : Set I} (hs : c.Node S) (hi : i ∈ S) (hj : j ∈ S) :
    c.cluster i j ⊆ S := by
  classical
  unfold cluster
  split
  · exact singleton_subset_iff.mpr hi
  · exact hs.2 i hi j hj ‹i ≠ j›

private def lengths (S : Set I) : Set ℝ := {t | ∃ i ∈ S, ∃ j ∈ S, c.g i j = t}

private theorem bounded (S : Set I) : BddBelow (c.lengths S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i,_,j,_,rfl⟩
  exact c.nonneg i j

private theorem height (i j : I) : sInf (c.lengths (c.cluster i j)) = c.g i j := by
  have hm : c.g i j ∈ c.lengths (c.cluster i j) :=
    ⟨i, (c.contains i j).1, j, (c.contains i j).2, rfl⟩
  refine le_antisymm (csInf_le (c.bounded _) hm) (le_csInf ⟨_,hm⟩ ?_)
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact c.bound i j hu hv

variable [Finite I]

private noncomputable def tree : Tree I where
  nodes := {S | c.Node S}
  root := ⟨.inr rfl, fun _ _ _ _ _ _ _ => trivial⟩
  leaf := c.single
  inhabited _ hs := hs.1
  nested S hs T ht := c.nested S T hs ht
  depth S := sInf (c.lengths S) - sInf (c.lengths univ)
  root_depth := sub_self _
  deeper S hs T _ h := by
    rcases hs.1 with ⟨i,hi⟩ | rfl
    · apply sub_le_sub_right
      refine csInf_le_csInf (c.bounded _) ⟨_,i,hi,i,hi,rfl⟩ ?_
      rintro _ ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, h hu, v, h hv, rfl⟩
    · rw [univ_subset_iff.mp h]
  ancestor := c.cluster
  node := c.node
  left i j := (c.contains i j).1
  right i j := (c.contains i j).2
  least i j _ hs := c.least i j hs

private theorem distance (i j : I) :
    c.tree.distance i j = c.g i i + c.g j j - 2 * c.g i j := by
  classical
  have single (i : I) : sInf (c.lengths {i}) = c.g i i := by
    simpa [cluster] using c.height i i
  simp only [Tree.distance, tree, single, height]
  ring

end Common

/-- The length shared by the paths from o to two sites is half the excess
of their route through o over their distance. The four-point condition
says that shared paths to any third site overlap up to the shorter length. -/
private noncomputable def fromRoot (h : ¬ FourPointGap X 0) (f : I → X) (o : X) :
    Common I where
  g i j := (dist (f i) o + dist (f j) o - dist (f i) (f j))/2
  nonneg i j := by
    linarith [dist_triangle (f i) o (f j), dist_comm o (f j)]
  symm i j := by rw [dist_comm (f i) (f j), add_comm (dist (f i) o)]
  branch i j k := by
    by_contra! he
    apply h
    rw [lt_min_iff] at he
    refine ⟨f i, f j, o, f k, ?_, ?_⟩ <;> linarith [dist_comm o (f k)]

theorem representable (h : ¬ FourPointGap X 0) (f : I → X) : Representable f := by
  rcases isEmpty_or_nonempty X with hX | hX
  · let c : Common I := ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ => rfl,
      fun _ _ _ => min_le_left _ _⟩
    exact ⟨c.tree, fun i => isEmptyElim (f i)⟩
  obtain ⟨o⟩ := hX
  refine ⟨(fromRoot h f o).tree, fun i j => ?_⟩
  rw [Common.distance]
  simp only [fromRoot, dist_self]
  ring

/-- Every finite list of sites, repetitions allowed, has exactly its
original distances in a finite weighted tree iff the four-point condition holds. -/
theorem four_point_iff :
    (¬ FourPointGap X 0) ↔ ∀ (I : Type) [Finite I] (f : I → X), Representable f := by
  refine ⟨fun h _ _ f => representable h f, ?_⟩
  rintro h ⟨p,q,r,s,h₁,h₂⟩
  obtain ⟨T,ht⟩ := h (Fin 4) ![p,q,r,s]
  have hmax := T.four_point 0 1 2 3
  simp only [← ht] at hmax
  change dist p q + dist r s ≤ max (dist p r + dist q s) (dist p s + dist q r) at hmax
  exact (max_lt (by linarith : dist p r + dist q s < dist p q + dist r s)
    (by linarith : dist p s + dist q r < dist p q + dist r s)).not_ge hmax

theorem nine_writes_iff [Nonempty X] :
    (¬ NineWrites.PossibleFinal X) ↔ ∀ (I : Type) [Finite I] (f : I → X), Representable f := by
  rw [NineWrites.possible_iff, four_point_iff]

theorem Tree.distance_self (T : Tree I) (i : I) : T.distance i i = 0 := by
  have h : T.ancestor i i = {i} :=
    Subset.antisymm (T.least _ _ _ (T.leaf i) rfl rfl) (singleton_subset_iff.mpr (T.left i i))
  rw [Tree.distance, h]
  ring

theorem Tree.distance_comm (T : Tree I) (i j : I) : T.distance i j = T.distance j i := by
  rw [Tree.distance, Tree.distance, T.ancestor_comm, add_comm]

theorem Tree.triangle (T : Tree I) (i j k : I) :
    T.distance i k ≤ T.distance i j + T.distance j k := by
  have h₁ := T.deeper _ (T.leaf j) _ (T.node i j) (singleton_subset_iff.mpr (T.right i j))
  have h₂ := T.deeper _ (T.leaf j) _ (T.node j k) (singleton_subset_iff.mpr (T.left j k))
  have h := T.shared i k j
  rw [T.ancestor_comm k j] at h
  unfold Tree.distance
  rcases min_le_iff.mp h with h | h <;> linarith

/-- Signals travel along the tree at unit speed. -/
noncomputable def Tree.delays (T : Tree I) : Delays I :=
  ⟨T.distance, T.distance_self, T.triangle⟩

/-- The forbidden final outcome cannot occur on a tree, even with
zero-length edges. Identify coincident labels before applying necessity. -/
theorem Tree.excludes_nine [Nonempty I] (T : Tree I) :
    ¬ ∃ E : Execution NineWrites.program T.delays.world,
      E.Final 0 1 ∧ E.Final 1 2 ∧ E.Final 2 3 := by
  rintro ⟨E, hx, hy, hz⟩
  let : PseudoMetricSpace I :=
    { dist := T.distance
      dist_self := T.distance_self
      dist_comm := T.distance_comm
      dist_triangle := T.triangle }
  let F : Execution NineWrites.program (World.rest (SeparationQuotient I)) :=
    { line := fun i => SeparationQuotient.mk (E.line i)
      regLine := fun r => SeparationQuotient.mk (E.regLine r)
      time := E.time
      time_lt := E.time_lt
      land_ne := E.land_ne }
  obtain ⟨p,q,r,s,h₁,h₂⟩ := NineWrites.necessary
    (X := SeparationQuotient I) ⟨F,hx,hy,hz⟩
  obtain ⟨p,rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨q,rfl⟩ := SeparationQuotient.surjective_mk q
  obtain ⟨r,rfl⟩ := SeparationQuotient.surjective_mk r
  obtain ⟨s,rfl⟩ := SeparationQuotient.surjective_mk s
  rw [add_zero] at h₁ h₂
  exact (max_lt h₁ h₂).not_ge (T.four_point p q r s)

variable {P : Program}

/-- A single index set for all sites of the apparatus. -/
def sites {M : World} (E : Execution P M) : P.Thread ⊕ P.Reg → M.Line :=
  Sum.elim E.line E.regLine

/-- An unused label supplies a site even for the empty apparatus. The tree
depends on this particular finite execution. -/
theorem replay [Nonempty X] (h : ¬ NineWrites.PossibleFinal X)
    (E : Execution P (Delays.metric X).world) :
    ∃ (T : Tree (Option (P.Thread ⊕ P.Reg))) (F : Execution P T.delays.world),
      (∀ i, F.issue i = E.issue i) ∧
      (∀ i j, T.distance (sites F i) (sites F j) = @dist X _ (sites E i) (sites E j)) ∧
      E.Agrees F := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let f : Option (P.Thread ⊕ P.Reg) → X := fun i => i.elim x (sites E)
  obtain ⟨T, hd⟩ := (nine_writes_iff.mp h) _ f
  let a (i : P.Thread) : Option (P.Thread ⊕ P.Reg) := some (.inl i)
  let b (r : P.Reg) : Option (P.Thread ⊕ P.Reg) := some (.inr r)
  have land (r : P.Reg) (i : P.Op) :
      E.issue i + T.delays (a (P.thread i)) (b r) = E.landing r i :=
    congrArg (E.issue i + ·) (hd (a (P.thread i)) (b r)).symm
  let F := Execution.ofTimes (P := P) T.delays a b E.issue E.time_lt (by
    intro r i j hi hj hne he
    rw [land, land] at he
    apply E.land_ne _ _ _ hi hj hne ⟨E.landing r i, trivial⟩ rfl
    exact congrArg (fun t : ℝ => ((⟨t,trivial⟩ : (univ : Set ℝ)) : WithTop (univ : Set ℝ))) he.symm)
  have land' (r : P.Reg) (i : P.Op) : F.landing r i = E.landing r i := land r i
  have order (r : P.Reg) (u w : P.Op) : E.land r u ≤ E.land r w ↔ F.land r u ≤ F.land r w := by
    rw [E.land_le, F.land_le, land', land']
  have known (r : P.Reg) (w i : P.Op) : E.Known r w i ↔ F.Known r w i := by
    rw [E.known_iff, F.known_iff, land']
    change E.landing r w + dist (f (b r)) (f (a (P.thread i))) ≤ E.issue i ↔
      E.landing r w + T.distance (b r) (a (P.thread i)) ≤ E.issue i
    rw [hd]
  refine ⟨T,F,fun i => rfl,?_,known,order,?_,?_⟩
  · rintro (i|i) (j|j) <;> exact (hd _ _).symm
  · intro v
    constructor
    · exact fun hr i r hi => Execution.returns_congr (fun w _ => known r w i)
        (fun u w _ _ _ _ => (order r u w).1) (hr i r hi)
    · exact fun hr i r hi => Execution.returns_congr (fun w _ => (known r w i).symm)
        (fun u w _ _ _ _ => (order r u w).2) (hr i r hi)
  · intro r v
    constructor
    · rintro (⟨w, hw, _, hm⟩ | h₀)
      exacts [.inl ⟨w, hw, F.lands _ _, fun j hj => (order r j w).1 (hm j hj)⟩, .inr h₀]
    · rintro (⟨w, hw, _, hm⟩ | h₀)
      exacts [.inl ⟨w, hw, E.lands _ _, fun j hj => (order r j w).2 (hm j hj)⟩, .inr h₀]

end PhysicalMemory.TreeMetric
