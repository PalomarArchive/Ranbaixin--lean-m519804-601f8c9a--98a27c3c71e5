module

public import Mathlib.Combinatorics.SimpleGraph.Tutte
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace MO519804
open scoped BigOperators
open SimpleGraph
universe u

def dominates {V : Type u} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ x : V, x ∈ D ∨ ∃ y ∈ D, G.Adj x y

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Convert between the two natural counts for a matching. -/
theorem matchingCard {M : G.Subgraph} (h : M.IsMatching) :
    M.verts.ncard = 2 * M.edgeSet.ncard := by
  classical
  rw [← M.image_coe_edgeSet_coe, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  change M.verts.toFinset.card = 2 * M.coe.edgeFinset.card
  rw [← M.coe.sum_degrees_eq_twice_card_edges]
  rw [Subgraph.isMatching_iff_forall_degree] at h
  calc
    _ = ∑ _x : M.verts, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Set.toFinset_card]
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [M.coe_degree]; convert (h x x.property).symm using 2

/-- Add a clique of universal vertices. -/
def pad (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inr a, .inr b => a ≠ b
    | _, _ => True
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact SimpleGraph.Adj.symm h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    constructor
    rintro (x|x)
    · exact G.loopless.irrefl x
    · exact fun h => h rfl

/-- A perfect matching after padding leaves at most r old vertices uncovered. -/
theorem pullbackMatching {r : ℕ} {P : (pad G r).Subgraph} (h : P.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ Fintype.card V ≤ 2 * M.edgeSet.ncard + r := by
  classical
  let M : G.Subgraph := {
    verts := {x | ∃ y : V, P.Adj (.inl x) (.inl y)}
    Adj := fun x y => P.Adj (.inl x) (.inl y)
    adj_sub := fun e => P.adj_sub e
    edge_vert := fun {_ y} e => ⟨y, e⟩
    symm := ⟨fun {_ _} e => e.symm⟩ }
  have hM : M.IsMatching := by
    rintro x ⟨y, hxy⟩
    exact ⟨y, hxy, fun _ e => Sum.inl.inj (h.1.eq_of_adj_left e hxy)⟩
  have hmate (x : ↥(M.vertsᶜ : Set V)) : ∃ a : Fin r, P.Adj (.inl x.val) (.inr a) := by
    obtain ⟨y, hy, -⟩ := Subgraph.isPerfectMatching_iff.mp h (.inl x.val)
    rcases y with y|a
    · exact (x.property ⟨y, hy⟩).elim
    · exact ⟨a, hy⟩
  choose mate he using hmate
  have hinj : Function.Injective mate := by
    intro x y hxy
    have e := he x
    rw [hxy] at e
    exact Subtype.ext (Sum.inl.inj (h.1.eq_of_adj_right e (he y)))
  have hle := Nat.card_le_card_of_injective mate hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  have hc := Set.ncard_compl_add_ncard M.verts
  rw [Nat.card_eq_fintype_card, matchingCard hM] at hc
  exact ⟨M, hM, by omega⟩

/-- The odd-component obstruction for the padded graph contains all the new vertices. -/
theorem padBarrier (r : ℕ) (heven : Even (Fintype.card V + r))
    (hfail : ∀ M : G.Subgraph, M.IsMatching → 2 * M.edgeSet.ncard + r < Fintype.card V) :
    ∃ U : Set (V ⊕ Fin r), (∀ a : Fin r, Sum.inr a ∈ U) ∧
      U.ncard + 2 ≤ ((⊤ : (pad G r).Subgraph).deleteVerts U).coe.oddComponents.ncard := by
  classical
  have no : ∀ P : (pad G r).Subgraph, ¬ P.IsPerfectMatching := by
    intro P h
    obtain ⟨M, hM, hle⟩ := pullbackMatching h
    exact (hfail M hM).not_ge hle
  have hev : Even (Nat.card (V ⊕ Fin r)) := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] using heven
  obtain ⟨U, hU⟩ := exists_isTutteViolator no hev
  let T := (⊤ : (pad G r).Subgraph).deleteVerts U
  have htotal : Nat.card T.verts + U.ncard = Nat.card (V ⊕ Fin r) := by
    rw [Nat.card_coe_set_eq]
    simpa [T, Subgraph.deleteVerts, Set.compl_eq_univ_sdiff] using Set.ncard_compl_add_ncard U
  have hpar := odd_ncard_oddComponents T.coe
  rw [Nat.odd_iff, Nat.odd_iff] at hpar
  rw [Nat.even_iff] at hev
  change U.ncard < T.coe.oddComponents.ncard at hU
  have htwo : U.ncard + 2 ≤ T.coe.oddComponents.ncard := by omega
  refine ⟨U, ?_, htwo⟩
  intro a
  by_contra ha
  let x : T.verts := ⟨.inr a, by simp [T, Subgraph.deleteVerts, ha]⟩
  have hall (C : T.coe.ConnectedComponent) : x ∈ C.supp := by
    obtain ⟨y, hy⟩ := C.nonempty_supp
    by_cases hxy : x = y
    · exact hxy.symm ▸ hy
    have e : T.coe.Adj x y := by
      have e' : (pad G r).Adj x.val y.val := by
        have hne : Sum.inr a ≠ y.val := fun h => hxy (Subtype.ext h)
        change (pad G r).Adj (.inr a) y.val
        generalize y.val = b at hne ⊢
        cases b with
        | inl b => trivial
        | inr b => exact fun h => hne (congrArg Sum.inr h)
      exact ⟨x.property, y.property, e'⟩
    exact (C.mem_supp_congr_adj e).mpr hy
  have hone : T.coe.oddComponents.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr
    (fun C _ D _ => ConnectedComponent.eq_of_common_vertex (hall C) (hall D))
  omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Project the padded Tutte obstruction back to actual vertex sets of G.
Only separation and cardinalities are used downstream, so no connectivity
certificate for individual blocks is needed. -/
theorem matchingCut (m : ℕ) (hdef : 2 * m + 2 ≤ Fintype.card V)
    (hmax : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m) :
    ∃ (S : Finset V) (ι : Type u) (_inst : Fintype ι) (C : ι → Finset V),
      (∀ x : V, x ∈ S ∨ ∃ i, x ∈ C i) ∧
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ x ∈ C i, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ C i) ∧
      (∀ i j, ∀ x ∈ C i, x ∈ C j → i = j) ∧
      S.card + 2 ≤ ∑ i, (C i).card % 2 ∧
      S.card + (∑ i, (C i).card / 2) ≤ m := by
  classical
  let r := Fintype.card V - (2 * m + 2)
  have hr : 2 * m + 2 + r = Fintype.card V := by omega
  obtain ⟨U, hU, htwo⟩ := padBarrier (G := G) r (Nat.even_iff.mpr (by omega))
    (fun M hM => by have := hmax M hM; omega)
  let T := (⊤ : (pad G r).Subgraph).deleteVerts U
  let H := T.coe
  let S := (Sum.inl ⁻¹' U : Set V).toFinset
  have hS (x : V) : x ∈ S ↔ Sum.inl x ∈ U := by simp [S]
  have hUcard : U.ncard = S.card + r := by
    have heq : U = Sum.inl '' (S : Set V) ∪ Sum.inr '' (Set.univ : Set (Fin r)) := by
      ext z
      rcases z with x|a
      · simp [hS]
      · simp [hU]
    have hd : Disjoint (Sum.inl '' (S : Set V) : Set (V ⊕ Fin r))
        (Sum.inr '' (Set.univ : Set (Fin r))) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, _, rfl⟩ ⟨a, _, he⟩
      cases he
    rw [heq, Set.ncard_union_eq hd, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  let C (i : H.ConnectedComponent) := (Sum.inl ⁻¹' (Subtype.val '' i.supp) : Set V).toFinset
  have hm (x : V) (i : H.ConnectedComponent) :
      x ∈ C i ↔ ∃ w : T.verts, w ∈ i.supp ∧ w.val = Sum.inl x := by
    simp only [C, Set.mem_toFinset, Set.mem_preimage, Set.mem_image]
  have old (w : T.verts) : ∃ x : V, w.val = Sum.inl x := by
    rcases w with ⟨x|a, hw⟩
    · exact ⟨x, rfl⟩
    · exact (hw.2 (hU a)).elim
  have hc (i : H.ConnectedComponent) : (C i).card = i.supp.ncard := by
    have heq : Sum.inl '' (C i : Set V) = Subtype.val '' i.supp := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hm x i).mp hx
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨x, hx⟩ := old w
        exact ⟨x, (hm x i).mpr ⟨w, hw, hx⟩, hx.symm⟩
    have h := congrArg Set.ncard heq
    rwa [Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset,
      Set.ncard_image_of_injective _ Subtype.val_injective] at h
  have hsum : ∑ i : H.ConnectedComponent, (C i).card = Nat.card T.verts := by
    have heq := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset T.verts)) (t := Finset.univ)
      (f := H.connectedComponentMk) (fun _ _ => Finset.mem_univ _)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, heq]
    apply Finset.sum_congr rfl
    intro i _
    rw [hc, Set.ncard_eq_toFinset_card']
    congr 1
    ext x
    simp [ConnectedComponent.mem_supp_iff]
  have hodd : ∑ i : H.ConnectedComponent, (C i).card % 2 = H.oddComponents.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    calc
      _ = ∑ i : H.ConnectedComponent, if Odd i.supp.ncard then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hc, Nat.odd_iff]
        split <;> omega
      _ = _ := by rw [Finset.sum_boole]; simp [oddComponents]
  have htotal : Nat.card T.verts + U.ncard = Fintype.card V + r := by
    rw [Nat.card_coe_set_eq]
    simpa [T, Subgraph.deleteVerts, Set.compl_eq_univ_sdiff, Nat.card_eq_fintype_card]
      using Set.ncard_compl_add_ncard U
  change U.ncard + 2 ≤ H.oddComponents.ncard at htwo
  refine ⟨S, H.ConnectedComponent, inferInstance, C, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro x
    by_cases h : x ∈ S
    · exact Or.inl h
    · have hx := mt (hS x).mpr h
      let w : T.verts := ⟨.inl x, by simp [T, Subgraph.deleteVerts, hx]⟩
      exact Or.inr ⟨H.connectedComponentMk w, (hm _ _).mpr ⟨w, rfl, rfl⟩⟩
  · intro i
    obtain ⟨w, hw⟩ := i.nonempty_supp
    obtain ⟨x, hx⟩ := old w
    exact ⟨x, (hm x i).mpr ⟨w, hw, hx⟩⟩
  · intro i x hx y e
    by_cases h : y ∈ S
    · exact Or.inl h
    have hy := mt (hS y).mpr h
    let v : T.verts := ⟨.inl y, by simp [T, Subgraph.deleteVerts, hy]⟩
    obtain ⟨w, hw, hwx⟩ := (hm x i).mp hx
    have e' : (pad G r).Adj w.val v.val := by rw [hwx]; exact e
    have hwv : H.Adj w v := ⟨w.property, v.property, e'⟩
    exact Or.inr ((hm y i).mpr ⟨v, (i.mem_supp_congr_adj hwv).mp hw, rfl⟩)
  · intro i j x hx hy
    obtain ⟨w, hw, hwx⟩ := (hm x i).mp hx
    obtain ⟨v, hv, hvx⟩ := (hm x j).mp hy
    have he : w = v := Subtype.ext (hwx.trans hvx.symm)
    exact ConnectedComponent.eq_of_common_vertex hw (he.symm ▸ hv)
  · have hid : (∑ i, (C i).card % 2) + 2 * (∑ i, (C i).card / 2) =
        ∑ i, (C i).card := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Nat.mod_add_div _ _
    omega
end

section
section
variable {V : Type*} {G : SimpleGraph V}

def Dom (G : SimpleGraph V) (R A : Finset V) : Prop := ∀ v ∈ R, v ∈ A ∨ ∃ w ∈ A, G.Adj v w
theorem liftDom {v : V} {A E : Finset V} (h : A ⊆ E)
    (hv : v ∈ A ∨ ∃ w ∈ A, G.Adj v w) : v ∈ E ∨ ∃ w ∈ E, G.Adj v w := by
  rcases hv with hv | ⟨w, hw, hvw⟩
  · exact Or.inl (h hv)
  · exact Or.inr ⟨w, h hw, hvw⟩
theorem independent (W : Finset V) :
    ∃ A : Finset V, A ⊆ W ∧ Dom G W A ∧ (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) := by
  classical
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases hW : W.Nonempty
    · obtain ⟨x, hx⟩ := hW
      let L := W.filter (fun y => y ≠ x ∧ ¬ G.Adj x y)
      have hLW : L ⊆ W := fun _ hy => (Finset.mem_filter.mp hy).1
      have hxL : x ∉ L := fun h => (Finset.mem_filter.mp h).2.1 rfl
      have hlt : L ⊂ W := ⟨hLW, fun h => hxL (h hx)⟩
      obtain ⟨A, hAL, hAd, hAi⟩ := ih L hlt
      refine ⟨insert x A, Finset.insert_subset hx (hAL.trans hLW), ?_, ?_⟩
      · intro v hv
        by_cases hvx : v = x
        · subst v
          exact Or.inl (Finset.mem_insert_self _ _)
        · by_cases hxv : G.Adj x v
          · exact Or.inr ⟨x, Finset.mem_insert_self _ _, SimpleGraph.Adj.symm hxv⟩
          · exact liftDom (fun _ h => Finset.mem_insert_of_mem h)
              (hAd v (Finset.mem_filter.mpr ⟨hv, hvx, hxv⟩))
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with hax | ha
        · subst a
          rcases Finset.mem_insert.mp hb with hbx | hb
          · subst b
            exact hab.ne rfl
          · exact (Finset.mem_filter.mp (hAL hb)).2.2 hab
        · rcases Finset.mem_insert.mp hb with hbx | hb
          · subst b
            exact (Finset.mem_filter.mp (hAL ha)).2.2 (SimpleGraph.Adj.symm hab)
          · exact hAi a ha b hb hab
    · refine ⟨∅, ?_, ?_, ?_⟩
      · simp
      · intro x hx
        exact (hW ⟨x, hx⟩).elim
      · simp
theorem half (W : Finset V) (hn : ∀ x ∈ W, ∃ y ∈ W, G.Adj x y) :
    ∃ A : Finset V, A ⊆ W ∧ Dom G W A ∧ 2 * A.card ≤ W.card := by
  classical
  obtain ⟨A, hAW, hAd, hAi⟩ := independent W
  have hsub : W \ A ⊆ W := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hcomp : Dom G W (W \ A) := by
    intro x hx
    by_cases hxA : x ∈ A
    · obtain ⟨y, hy, hxy⟩ := hn x hx
      have hyA : y ∉ A := fun h => hAi x hxA y h hxy
      exact Or.inr ⟨y, Finset.mem_sdiff.mpr ⟨hy, hyA⟩, hxy⟩
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
  have hc := Finset.card_sdiff_of_subset hAW
  have hle := Finset.card_le_card hAW
  by_cases hh : A.card ≤ (W \ A).card
  · exact ⟨A, hAW, hAd, by omega⟩
  · exact ⟨W \ A, hsub, hcomp, by omega⟩
end

theorem extendAcrossBoundary {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C B P : Finset V) (d : ℕ) (hd : 2 ≤ d)
    (hBC : B ⊆ C) (hB : B.Nonempty) (hR : (C \ B).Nonempty)
    (ht : ∀ ⦃x y z : V⦄, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (hP : ∀ v ∈ B, v ∈ P ∨ ∃ w ∈ P, G.Adj v w)
    (hdeg : ∀ v ∈ C \ B, d ≤ (C.filter (G.Adj v)).card) :
    ∃ D : Finset V, D ⊆ C ∧
      (∀ v ∈ C, v ∈ P ∪ D ∨ ∃ w ∈ P ∪ D, G.Adj v w) ∧
      2 * D.card + d ≤ C.card + 1 := by
    classical
    have pack (U : Finset V) (k : ℕ) (hk : k ≤ d + 1) (hu : k ≤ U.card)
        (I : Finset V) :
        (∀ x ∈ I, d ≤ (U.filter (G.Adj x)).card) →
        ∃ A : Finset V, A ⊆ I ∪ U ∧ Dom G I A ∧ 2 * A.card + k ≤ I.card + U.card + 1 := by
      let N (x : V) := U.filter (G.Adj x)
      induction I using Finset.strongInductionOn with
      | _ I ih =>
        intro hI
        by_cases hp : ∃ x ∈ I, ∃ z ∈ I, x ≠ z ∧ ∃ y ∈ N x, y ∈ N z
        · obtain ⟨x, hx, z, hz, hxz, y, hy, hyz⟩ := hp
          let J := (I.erase x).erase z
          have hz' : z ∈ I.erase x := Finset.mem_erase.mpr ⟨hxz.symm, hz⟩
          have hJI : J ⊆ I := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
          have hlt : J ⊂ I := ⟨hJI, fun h => Finset.notMem_erase z (I.erase x) (h hz)⟩
          obtain ⟨A, hA, hAd, hcard⟩ := ih J hlt (fun v hv => hI v (hJI hv))
          refine ⟨insert y A, ?_, ?_, ?_⟩
          · intro v hv
            rcases Finset.mem_insert.mp hv with h | h
            · subst v
              exact Finset.mem_union_right _ (Finset.mem_filter.mp hy).1
            · rcases Finset.mem_union.mp (hA h) with hvJ | hvU
              · exact Finset.mem_union_left _ (hJI hvJ)
              · exact Finset.mem_union_right _ hvU
          · intro v hv
            by_cases hvx : v = x
            · subst v
              exact Or.inr ⟨y, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hy).2⟩
            · by_cases hvz : v = z
              · subst v
                exact Or.inr ⟨y, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hyz).2⟩
              · have hvJ : v ∈ J := Finset.mem_erase.mpr ⟨hvz, Finset.mem_erase.mpr ⟨hvx, hv⟩⟩
                exact liftDom (fun _ h => Finset.mem_insert_of_mem h) (hAd v hvJ)
          · have h₁ := Finset.card_erase_add_one hx
            have h₂ : J.card + 1 = (I.erase x).card := Finset.card_erase_add_one hz'
            have h₃ := Finset.card_insert_le y A
            omega
        · have hdis : (I : Set V).PairwiseDisjoint N := by
            intro x hx z hz hne
            exact Finset.disjoint_left.mpr fun {_} hy hyz => hp ⟨x, hx, z, hz, hne, _, hy, hyz⟩
          have hcount : I.card * d ≤ U.card := calc
            I.card * d = ∑ _x ∈ I, d := by simp
            _ ≤ ∑ x ∈ I, (N x).card := Finset.sum_le_sum hI
            _ = (I.biUnion N).card := (Finset.card_biUnion hdis).symm
            _ ≤ U.card := Finset.card_le_card (by
              intro y hy
              obtain ⟨x, _, hxy⟩ := Finset.mem_biUnion.mp hy
              exact (Finset.mem_filter.mp hxy).1)
          have hb : I.card + k ≤ U.card + 1 := by
            by_cases hm : I.card ≤ 1
            · omega
            · have hmul := Nat.mul_le_mul_left (I.card - 1) hd
              have hs : I.card = (I.card - 1) + 1 := by omega
              have heq : I.card * d = (I.card - 1) * d + d := calc
                I.card * d = ((I.card - 1) + 1) * d := congrArg (fun n : ℕ => n * d) hs
                _ = (I.card - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
              omega
          exact ⟨I, fun _ hv => Finset.mem_union_left _ hv, fun _ hv => Or.inl hv, by omega⟩
    have cover (R U : Finset V) (k : ℕ) (hk : k ≤ d + 1) (hu : k ≤ U.card)
        (hnear : ∀ v ∈ R, (¬ ∃ w ∈ R, G.Adj v w) → d ≤ (U.filter (G.Adj v)).card) :
        ∃ A : Finset V, A ⊆ R ∪ U ∧ Dom G R A ∧ 2 * A.card + k ≤ R.card + U.card + 1 := by
      let W := R.filter (fun v => ∃ w ∈ R, G.Adj v w)
      let I := R \ W
      have hWR : W ⊆ R := fun _ hv => (Finset.mem_filter.mp hv).1
      have hw : ∀ v ∈ W, ∃ w ∈ W, G.Adj v w := by
        intro v hv
        obtain ⟨hvR, w, hwR, hvw⟩ := Finset.mem_filter.mp hv
        exact ⟨w, Finset.mem_filter.mpr ⟨hwR, v, hvR, SimpleGraph.Adj.symm hvw⟩, hvw⟩
      have hi : ∀ v ∈ I, d ≤ (U.filter (G.Adj v)).card := by
        intro v hv
        obtain ⟨hvR, hvW⟩ := Finset.mem_sdiff.mp hv
        exact hnear v hvR (fun h => hvW (Finset.mem_filter.mpr ⟨hvR, h⟩))
      obtain ⟨A, hAW, hAd, hAc⟩ := half W hw
      obtain ⟨E, hE, hEd, hEc⟩ := pack U k hk hu I hi
      refine ⟨A ∪ E, ?_, ?_, ?_⟩
      · intro v hv
        rcases Finset.mem_union.mp hv with hvA | hvE
        · exact Finset.mem_union_left _ (hWR (hAW hvA))
        · rcases Finset.mem_union.mp (hE hvE) with hvI | hvU
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp hvI).1
          · exact Finset.mem_union_right _ hvU
      · intro v hv
        by_cases hvW : v ∈ W
        · exact liftDom (fun _ h => Finset.mem_union_left _ h) (hAd v hvW)
        · exact liftDom (fun _ h => Finset.mem_union_right _ h) (hEd v (Finset.mem_sdiff.mpr ⟨hv, hvW⟩))
      · have hc : I.card = R.card - W.card := Finset.card_sdiff_of_subset hWR
        have hle := Finset.card_le_card hWR
        have hAE := Finset.card_union_le A E
        omega
    by_cases he : ∃ a ∈ C \ B, ∃ b ∈ C \ B, G.Adj a b
    · obtain ⟨z, hz⟩ := hB
      obtain ⟨a, ha, b, hb, hab⟩ := he
      have hx' : ∃ x ∈ C \ B, ¬ G.Adj x z := by
        by_cases haz : G.Adj a z
        · exact ⟨b, hb, fun hbz => ht (SimpleGraph.Adj.symm haz) (SimpleGraph.Adj.symm hbz) hab⟩
        · exact ⟨a, ha, haz⟩
      obtain ⟨x, hx, hxz⟩ := hx'
      have hxC := (Finset.mem_sdiff.mp hx).1
      let U := B ∪ C.filter (G.Adj x)
      let F := insert x U
      let R := C \ F
      have hUC : U ⊆ C := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvB | hvN
        · exact hBC hvB
        · exact (Finset.mem_filter.mp hvN).1
      have hFC : F ⊆ C := Finset.insert_subset hxC hUC
      have hxU : x ∉ U := by
        intro h
        rcases Finset.mem_union.mp h with hxB | hxN
        · exact (Finset.mem_sdiff.mp hx).2 hxB
        · exact (Finset.mem_filter.mp hxN).2.ne rfl
      have hzN : z ∉ C.filter (G.Adj x) := fun h => hxz (Finset.mem_filter.mp h).2
      have hzU : insert z (C.filter (G.Adj x)) ⊆ U :=
        Finset.insert_subset (Finset.mem_union_left _ hz) (fun _ h => Finset.mem_union_right _ h)
      have hu : d + 1 ≤ U.card := by
        have hsize := Finset.card_le_card hzU
        rw [Finset.card_insert_of_notMem hzN] at hsize
        have hdx := hdeg x hx
        omega
      have hnear : ∀ v ∈ R, (¬ ∃ w ∈ R, G.Adj v w) → d ≤ (U.filter (G.Adj v)).card := by
        intro v hv hvnone
        obtain ⟨hvC, hvF⟩ := Finset.mem_sdiff.mp hv
        have hvB : v ∉ B := fun h => hvF (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
        have hsub : C.filter (G.Adj v) ⊆ U.filter (G.Adj v) := by
          intro w hw
          obtain ⟨hwC, hvw⟩ := Finset.mem_filter.mp hw
          have hwF : w ∈ F := by
            by_contra h
            exact hvnone ⟨w, Finset.mem_sdiff.mpr ⟨hwC, h⟩, hvw⟩
          have hwU : w ∈ U := by
            rcases Finset.mem_insert.mp hwF with h | h
            · subst w
              have hvN : v ∈ C.filter (G.Adj x) := Finset.mem_filter.mpr ⟨hvC, SimpleGraph.Adj.symm hvw⟩
              exact (hvF (Finset.mem_insert_of_mem (Finset.mem_union_right _ hvN))).elim
            · exact h
          exact Finset.mem_filter.mpr ⟨hwU, hvw⟩
        exact (hdeg v (Finset.mem_sdiff.mpr ⟨hvC, hvB⟩)).trans (Finset.card_le_card hsub)
      obtain ⟨A, hA, hAd, hcard⟩ := cover R U (d + 1) (le_refl _) hu hnear
      have hxD : x ∈ P ∪ insert x A := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      refine ⟨insert x A, ?_, ?_, ?_⟩
      · apply Finset.insert_subset hxC
        intro v hv
        rcases Finset.mem_union.mp (hA hv) with hvR | hvU
        · exact (Finset.mem_sdiff.mp hvR).1
        · exact hUC hvU
      · intro v hv
        by_cases hvF : v ∈ F
        · rcases Finset.mem_insert.mp hvF with hvx | hvU
          · subst v
            exact Or.inl hxD
          · rcases Finset.mem_union.mp hvU with hvB | hvN
            · exact liftDom (fun _ h => Finset.mem_union_left _ h) (hP v hvB)
            · exact Or.inr ⟨x, hxD, SimpleGraph.Adj.symm (Finset.mem_filter.mp hvN).2⟩
        · exact liftDom (fun _ h => Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
            (hAd v (Finset.mem_sdiff.mpr ⟨hv, hvF⟩))
      · have hRC : R.card = C.card - F.card := Finset.card_sdiff_of_subset hFC
        have hFU : F.card = U.card + 1 := Finset.card_insert_of_notMem hxU
        have hle := Finset.card_le_card hFC
        have hc := Finset.card_insert_le x A
        omega
    · have hnear : ∀ v ∈ C \ B, d ≤ (B.filter (G.Adj v)).card := by
        intro v hv
        have hsub : C.filter (G.Adj v) ⊆ B.filter (G.Adj v) := by
          intro w hw
          obtain ⟨hwC, hvw⟩ := Finset.mem_filter.mp hw
          have hwB : w ∈ B := by
            by_contra h
            exact he ⟨v, hv, w, Finset.mem_sdiff.mpr ⟨hwC, h⟩, hvw⟩
          exact Finset.mem_filter.mpr ⟨hwB, hvw⟩
        exact (hdeg v hv).trans (Finset.card_le_card hsub)
      obtain ⟨v, hv⟩ := hR
      have hu : d ≤ B.card := (hnear v hv).trans (Finset.card_le_card (by
        intro w hw
        exact (Finset.mem_filter.mp hw).1))
      obtain ⟨A, hA, hAd, hcard⟩ := cover (C \ B) B d (by omega) hu (fun w hw _ => hnear w hw)
      refine ⟨A, ?_, ?_, ?_⟩
      · intro w hw
        rcases Finset.mem_union.mp (hA hw) with hwR | hwB
        · exact (Finset.mem_sdiff.mp hwR).1
        · exact hBC hwB
      · intro w hw
        by_cases hwB : w ∈ B
        · exact liftDom (fun _ h => Finset.mem_union_left _ h) (hP w hwB)
        · exact liftDom (fun _ h => Finset.mem_union_right _ h) (hAd w (Finset.mem_sdiff.mpr ⟨hw, hwB⟩))
      · have hc := Finset.card_sdiff_of_subset hBC
        have hle := Finset.card_le_card hBC
        omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem noTriangle (ht : G.CliqueFree 3) ⦃x y z : V⦄
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
  G.isIndepSet_neighborSet_of_triangleFree ht x hxy hxz hyz.ne hyz

theorem edgeBound [DecidableEq V] (ht : G.CliqueFree 3) {x y : V} (e : G.Adj x y) :
    (G.neighborFinset x ∪ G.neighborFinset y).card = G.degree x + G.degree y := by
  have hd : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    refine Finset.disjoint_left.mpr fun {z} hx hy => noTriangle (z := z) ht e ?_ ?_
    · exact (G.mem_neighborFinset _ _).mp hx
    · exact (G.mem_neighborFinset _ _).mp hy
  exact Finset.card_union_of_disjoint hd

theorem degreeLower (x : V) : G.minDegree ≤ (G.neighborFinset x).card :=
  G.minDegree_le_degree x

omit [Fintype V] [DecidableRel G.Adj] in
theorem halfWithIsolates [DecidableEq V] {P C : Finset V}
    (hi : ∀ x ∈ C, (¬ ∃ y ∈ C, G.Adj x y) → ∃ y ∈ P, G.Adj x y) :
    ∃ A : Finset V, Dom G C (P ∪ A) ∧ A.card ≤ C.card / 2 := by
  classical
  let W := C.filter (fun x => ∃ y ∈ C, G.Adj x y)
  have hw : ∀ x ∈ W, ∃ y ∈ W, G.Adj x y := by
    intro x hx
    obtain ⟨hxC, y, hyC, hxy⟩ := Finset.mem_filter.mp hx
    exact ⟨y, Finset.mem_filter.mpr ⟨hyC, x, hxC, hxy.symm⟩, hxy⟩
  obtain ⟨A, -, hA, ha⟩ := half W hw
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    by_cases h : x ∈ W
    · exact liftDom (Finset.subset_union_right) (hA x h)
    · exact liftDom (Finset.subset_union_left)
        (Or.inr (hi x hx (fun e => h (Finset.mem_filter.mpr ⟨hx, e⟩))))
  · have hle : W.card ≤ C.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Charge the savings once per odd block, before taking the union. -/
theorem assembleDom [DecidableEq V] {ι : Type*} [Fintype ι] {S : Finset V} {C : ι → Finset V}
    (hcover : ∀ x : V, x ∈ S ∨ ∃ i, x ∈ C i)
    (P : Finset V) (hP : Dom G S P) (t : ℕ)
    (hblock : ∀ i, ∃ A : Finset V, Dom G (C i) (P ∪ A) ∧
      A.card + t * ((C i).card % 2) ≤ (C i).card / 2) :
    ∃ D : Finset V, dominates G D ∧ D.card + t * (∑ i, (C i).card % 2) ≤
      P.card + ∑ i, (C i).card / 2 := by
  classical
  choose A ha hsize using hblock
  let U := Finset.univ.biUnion A
  refine ⟨P ∪ U, ?_, ?_⟩
  · intro x
    rcases hcover x with hx | ⟨i, hi⟩
    · exact liftDom Finset.subset_union_left (hP _ hx)
    · have hsub : A i ⊆ U := fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩
      exact liftDom (Finset.union_subset_union_right hsub) (ha i x hi)
  · have h : (∑ i, ((A i).card + t * ((C i).card % 2))) ≤ ∑ i, (C i).card / 2 :=
      Finset.sum_le_sum fun i _ => hsize i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have hu : U.card ≤ ∑ i, (A i).card := Finset.card_biUnion_le
    have := Finset.card_union_le P U
    omega

/-- Every nontrivial odd block with boundary saves a uniform amount. -/
theorem saveBlock [DecidableEq V] (ht : G.CliqueFree 3) (hd : 3 ≤ G.minDegree)
    {S C : Finset V} (hnear : ∃ x ∈ C, ∃ y ∈ S, G.Adj x y)
    (hsep : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ C)
    (hni : ∀ x ∈ C, ∃ y ∈ C, G.Adj x y)
    (t : ℕ) (ht1 : 2 * t + 1 ≤ G.minDegree) (ht2 : t = 1 ∨ S.card < G.minDegree) :
    ∃ A : Finset V, Dom G C (S ∪ A) ∧ A.card + t * (C.card % 2) ≤ C.card / 2 := by
  classical
  by_cases he : C.card % 2 = 0
  · obtain ⟨A, -, hA, ha⟩ := half C hni
    refine ⟨A, fun x hx => liftDom Finset.subset_union_right (hA x hx), ?_⟩
    rw [he, Nat.mul_zero]
    omega
  have ho : C.card % 2 = 1 := by omega
  rw [ho, Nat.mul_one]
  let B := C.filter (fun x => ∃ y ∈ S, G.Adj x y)
  obtain ⟨x, hx, hxy⟩ := hnear
  have hB : B.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, hxy⟩⟩
  by_cases hR : (C \ B).Nonempty
  · have deg (v : V) (hv : v ∈ C \ B) : G.minDegree ≤ (C.filter (G.Adj v)).card := by
      apply (degreeLower (G := G) v).trans
      apply Finset.card_le_card
      intro w hw
      have e := (G.mem_neighborFinset _ _).mp hw
      obtain ⟨hvC, hvB⟩ := Finset.mem_sdiff.mp hv
      exact Finset.mem_filter.mpr ⟨(hsep v hvC w e).resolve_left
        (fun h => hvB (Finset.mem_filter.mpr ⟨hvC, w, h, e⟩)), e⟩
    obtain ⟨A, -, hA, ha⟩ := extendAcrossBoundary G C B S G.minDegree (by omega)
      (Finset.filter_subset _ _) hB hR (noTriangle ht)
      (fun _ hv => Or.inr (Finset.mem_filter.mp hv).2) deg
    exact ⟨A, hA, by omega⟩
  refine ⟨∅, ?_, ?_⟩
  · intro v hv
    have h : v ∈ B := by
      by_contra h
      exact hR ⟨v, Finset.mem_sdiff.mpr ⟨hv, h⟩⟩
    exact liftDom Finset.subset_union_left (Or.inr (Finset.mem_filter.mp h).2)
  · obtain ⟨y, hy, e⟩ := hni x hx
    rw [Finset.card_empty]
    rcases ht2 with rfl | hs
    · have h2 : 1 < C.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, e.ne⟩
      omega
    · have hsub : G.neighborFinset x ∪ G.neighborFinset y ⊆ S ∪ C := by
        intro v hv
        apply Finset.mem_union.mpr
        rcases Finset.mem_union.mp hv with h | h
        · exact hsep x hx v ((G.mem_neighborFinset _ _).mp h)
        · exact hsep y hy v ((G.mem_neighborFinset _ _).mp h)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [edgeBound ht e] at hle
      have := G.minDegree_le_degree x
      have := G.minDegree_le_degree y
      omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem noIsolates (hn : 3 ≤ Fintype.card V) (hc : G.Connected) (x : V) :
    ∃ y, G.Adj x y := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hc.preconnected.exists_adj_of_nontrivial x

end

theorem extrema {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ (D : Finset V) (M : G.Subgraph), dominates G D ∧
      (∀ E : Finset V, dominates G E → D.card ≤ E.card) ∧
      M.IsMatching ∧ (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) := by
  classical
  let := Fintype.ofFinite G.Subgraph
  let X := Finset.univ.filter (dominates G)
  let Y := Finset.univ.filter (fun M : G.Subgraph => M.IsMatching)
  have hx : X.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun x => Or.inl (Finset.mem_univ x)⟩⟩
  have hy : Y.Nonempty := ⟨⊥, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun _ h => False.elim h⟩⟩
  obtain ⟨D, hD, hd⟩ := X.exists_min_image Finset.card hx
  obtain ⟨M, hM, hm⟩ := Y.exists_max_image (fun N => N.edgeSet.ncard) hy
  exact ⟨D, M, (Finset.mem_filter.mp hD).2,
    fun E hE => hd E (Finset.mem_filter.mpr ⟨Finset.mem_univ E, hE⟩),
    (Finset.mem_filter.mp hM).2,
    fun N hN => hm N (Finset.mem_filter.mpr ⟨Finset.mem_univ N, hN⟩)⟩

section
variable {α β : Type*}

/-- Cover a family of neighborhoods, paying once for each shared pair.
    No lower bound on the intersections is assumed. -/
theorem pairCover (I : Finset α) (U : Finset β) (N : α → Finset β)
    (b : ℕ) (hb : 0 < b)
    (hsub : ∀ x ∈ I, N x ⊆ U) (hsize : ∀ x ∈ I, b ≤ (N x).card) :
    ∃ W : Finset β, W ⊆ U ∧ (∀ x ∈ I, ∃ y ∈ W, y ∈ N x) ∧
      2 * W.card ≤ I.card + U.card / b := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases pair : ∃ x ∈ I, ∃ z ∈ I, x ≠ z ∧ ∃ y ∈ N x, y ∈ N z
    · obtain ⟨x,hx,z,hz,hxz,y,hy,hyz⟩ := pair
      let J := (I.erase x).erase z
      have sub : J ⊆ I := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hz' : z ∈ I.erase x := Finset.mem_erase.mpr ⟨Ne.symm hxz,hz⟩
      have hj : J ⊂ I := ⟨sub, fun inclusion =>
        Finset.notMem_erase z (I.erase x) (inclusion hz)⟩
      obtain ⟨W,hw,hcover,hbound⟩ := ih J hj (fun a ha => hsub a (sub ha))
        (fun a ha => hsize a (sub ha))
      refine ⟨insert y W, Finset.insert_subset (hsub x hx hy) hw, ?_, ?_⟩
      · intro a ha
        by_cases ex : a = x
        · exact ⟨y, Finset.mem_insert_self _ _, ex.symm ▸ hy⟩
        by_cases ez : a = z
        · exact ⟨y, Finset.mem_insert_self _ _, ez.symm ▸ hyz⟩
        obtain ⟨v,hv,hav⟩ := hcover a (Finset.mem_erase.mpr ⟨ez,Finset.mem_erase.mpr ⟨ex,ha⟩⟩)
        exact ⟨v, Finset.mem_insert_of_mem hv, hav⟩
      · have h₁ := Finset.card_erase_add_one hx
        have h₂ : J.card + 1 = (I.erase x).card := Finset.card_erase_add_one hz'
        have h₃ := Finset.card_insert_le y W
        omega
    · have dis : (I : Set α).PairwiseDisjoint N := by
        intro x hx z hz hne
        exact Finset.disjoint_left.mpr fun {_} hy hyz => pair ⟨x,hx,z,hz,hne,_,hy,hyz⟩
      have lower : I.card * b ≤ U.card := calc
        I.card * b = ∑ _x ∈ I, b := by simp
        _ ≤ ∑ x ∈ I, (N x).card := Finset.sum_le_sum hsize
        _ = (I.biUnion N).card := (Finset.card_biUnion dis).symm
        _ ≤ U.card := Finset.card_le_card (by
          intro y hy
          obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hy
          exact hsub x hx h)
      have each (x : ↥I) : (N x).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le hb (hsize x x.property))
      let f := fun x : ↥I => (each x).choose
      refine ⟨I.attach.image f, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
        exact hsub x x.property (each x).choose_spec
      · intro x hx
        exact ⟨f ⟨x,hx⟩, Finset.mem_image_of_mem f (Finset.mem_attach _ _), (each ⟨x,hx⟩).choose_spec⟩
      · have hdiv := (Nat.le_div_iff_mul_le hb).mpr lower
        have hcard : (I.attach.image f).card ≤ I.card := by
          simpa using (Finset.card_image_le (s := I.attach) (f := f))
        omega

end

section
variable {V : Type u} {G : SimpleGraph V}

theorem combineDom [DecidableEq V] {R S A B : Finset V} (ha : Dom G R A) (hb : Dom G S B) :
    Dom G (R ∪ S) (A ∪ B) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact liftDom Finset.subset_union_left (ha x h)
  · exact liftDom Finset.subset_union_right (hb x h)

variable [Fintype V] [DecidableRel G.Adj]

theorem coverR [DecidableEq V] (R U : Finset V) (b : ℕ) (hb : 0 < b)
    (hiso : ∀ x ∈ R, (¬ ∃ y ∈ R, G.Adj x y) → b ≤ (G.neighborFinset x ∩ U).card) :
    ∃ A : Finset V, Dom G R A ∧ 2 * A.card ≤ R.card + U.card / b := by
  classical
  let W := R.filter (fun x => ∃ y ∈ R, G.Adj x y)
  let I := R \ W
  have hi (x : V) (hx : x ∈ I) : b ≤ (G.neighborFinset x ∩ U).card := by
    obtain ⟨hxR, hxW⟩ := Finset.mem_sdiff.mp hx
    exact hiso x hxR (fun h => hxW (Finset.mem_filter.mpr ⟨hxR, h⟩))
  have hn : ∀ x ∈ W, ∃ y ∈ W, G.Adj x y := by
    intro x hx
    obtain ⟨hxR, y, hyR, e⟩ := Finset.mem_filter.mp hx
    exact ⟨y, Finset.mem_filter.mpr ⟨hyR, x, hxR, e.symm⟩, e⟩
  obtain ⟨A, -, ha, hA⟩ := half W hn
  obtain ⟨B, -, hb', hB⟩ := pairCover I U (fun x => G.neighborFinset x ∩ U) b hb
    (fun _ _ => Finset.inter_subset_right) hi
  have hd : Dom G I B := by
    intro x hx
    obtain ⟨y, hy, e⟩ := hb' x hx
    exact Or.inr ⟨y, hy, (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp e).1⟩
  refine ⟨A ∪ B, ?_, ?_⟩
  · intro x hx
    apply combineDom ha hd x
    by_cases h : x ∈ W
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  · have hWR : W ⊆ R := Finset.filter_subset _ _
    have hc : I.card = R.card - W.card := Finset.card_sdiff_of_subset hWR
    have := Finset.card_le_card hWR
    have := Finset.card_union_le A B
    omega

omit [Fintype V] in
theorem intersectBig [DecidableEq V] {U A B : Finset V}
    (ha : A ⊆ U) (hb : B ⊆ U) (hc : U.card < A.card + B.card) :
    ∃ p ∈ A, p ∈ B := by
  by_contra h
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun {_} x y => h ⟨_, x, y⟩
  have := Finset.card_le_card (Finset.union_subset ha hb)
  rw [Finset.card_union_of_disjoint hd] at this
  omega

theorem coverPairs {I U : Finset V} (hd : 3 ≤ G.minDegree)
    (hu : U.card + 2 = 2 * G.minDegree)
    (hi : ∀ x ∈ I, G.neighborFinset x ⊆ U) :
    ∃ A : Finset V, Dom G I A ∧ 2 * A.card ≤ I.card + 1 := by
  obtain ⟨A, -, hA, hs⟩ := pairCover I U (fun x => G.neighborFinset x) G.minDegree (by omega)
    hi (fun x _ => degreeLower x)
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, e⟩ := hA x hx
    exact Or.inr ⟨y, hy, (G.mem_neighborFinset _ _).mp e⟩
  · have : U.card / G.minDegree < 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega

theorem edgeComplete [DecidableEq V] (ht : G.CliqueFree 3)
    {U : Finset V} (hu : U.card + 2 = 2 * G.minDegree)
    {x y : V} (e : G.Adj x y)
    (hx : ∀ z, G.Adj x z → z ∈ U ∨ z = y)
    (hy : ∀ z, G.Adj y z → z ∈ U ∨ z = x) :
    ∀ p ∈ U, G.Adj x p ∨ G.Adj y p := by
  have hsub : G.neighborFinset x ∪ G.neighborFinset y ⊆ insert x (insert y U) := by
    intro p hp
    simp only [Finset.mem_insert]
    rcases Finset.mem_union.mp hp with h | h
    · exact Or.inr (hx p ((G.mem_neighborFinset _ _).mp h)).symm
    · rcases hy p ((G.mem_neighborFinset _ _).mp h) with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
  have heq := Finset.eq_of_subset_of_card_le hsub (by
    rw [edgeBound ht e]
    have := Finset.card_insert_le x (insert y U)
    have := Finset.card_insert_le y U
    have := G.minDegree_le_degree x
    have := G.minDegree_le_degree y
    omega)
  intro p hp
  have hm : p ∈ G.neighborFinset x ∪ G.neighborFinset y :=
    heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  simpa using hm
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At most one prescribed vertex of S is needed to include u at half cost in C. -/
theorem reserveOne [DecidableEq V] {S C : Finset V} {u : V} (hu : u ∈ C)
    (hd : 2 ≤ G.minDegree) (hsep : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ C)
    (hne : ¬ G.neighborFinset u ⊆ S) :
    ∃ Z : Finset V, Z ⊆ S ∧ Z.card ≤ 1 ∧
      ∀ P : Finset V, Z ⊆ P → (∀ x, G.neighborFinset x ⊆ S → ∃ y ∈ P, G.Adj x y) →
        ∃ A : Finset V, u ∈ A ∧ Dom G C (P ∪ A) ∧ A.card ≤ C.card / 2 := by
  classical
  let U := G.neighborFinset u ∩ C
  let R := C \ insert u U
  let L := R.filter (fun x => ∃ y ∈ C, G.Adj x y)
  have hsub : insert u U ⊆ C := Finset.insert_subset hu Finset.inter_subset_right
  have huU : u ∉ U := fun h => G.notMem_neighborFinset_self _ (Finset.mem_inter.mp h).1
  have hU : 0 < U.card := by
    obtain ⟨y, hy, hyS⟩ := Finset.not_subset.mp hne
    exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
      ⟨hy, (hsep u hu y ((G.mem_neighborFinset _ _).mp hy)).resolve_left hyS⟩⟩
  have hL : L ⊆ R := Finset.filter_subset _ _
  have inside (x : V) (hx : x ∈ L) (hi : ¬ ∃ y ∈ L, G.Adj x y)
      (y : V) (hy : y ∈ C) (e : G.Adj x y) : y ∈ U := by
    obtain ⟨hxC, hxn⟩ := Finset.mem_sdiff.mp (hL hx)
    have hf : y ∈ insert u U := by
      by_contra hy'
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨hy, hy'⟩
      exact hi ⟨y, Finset.mem_filter.mpr ⟨hyR, x, hxC, e.symm⟩, e⟩
    rcases Finset.mem_insert.mp hf with rfl | hyU
    · exact (hxn (Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr e.symm, hxC⟩))).elim
    · exact hyU
  obtain ⟨Z, hZS, hZ, cover⟩ :
      ∃ Z : Finset V, Z ⊆ S ∧ Z.card ≤ 1 ∧ ∀ P : Finset V, Z ⊆ P →
        ∃ A : Finset V, Dom G L (P ∪ A) ∧ 2 * A.card + 1 ≤ L.card + U.card := by
    by_cases low : ∃ z ∈ L, (¬ ∃ y ∈ L, G.Adj z y) ∧ (G.neighborFinset z ∩ U).card < 2
    · obtain ⟨z, hz, hi, hlow⟩ := low
      obtain ⟨p, hp, hpS⟩ : ∃ p ∈ G.neighborFinset z, p ∈ S := by
        by_contra h
        have hs : G.neighborFinset z ⊆ G.neighborFinset z ∩ U := by
          intro p hp
          have e := (G.mem_neighborFinset _ _).mp hp
          have hpC := (hsep z (Finset.mem_sdiff.mp (hL hz)).1 p e).resolve_left
            (fun hpS => h ⟨p, hp, hpS⟩)
          exact Finset.mem_inter.mpr ⟨hp, inside z hz hi p hpC e⟩
        have := (degreeLower z).trans (Finset.card_le_card hs)
        omega
      refine ⟨{p}, Finset.singleton_subset_iff.mpr hpS, by simp, ?_⟩
      intro P hP
      have near (x : V) (hx : x ∈ L.erase z) (hn : ¬ ∃ y ∈ L.erase z, G.Adj x y) :
          1 ≤ (G.neighborFinset x ∩ U).card := by
        have hxL := (Finset.mem_erase.mp hx).2
        have hxI : ¬ ∃ y ∈ L, G.Adj x y := by
          rintro ⟨y, hy, e⟩
          by_cases h : y = z
          · exact hi ⟨x, hxL, h ▸ e.symm⟩
          · exact hn ⟨y, Finset.mem_erase.mpr ⟨h, hy⟩, e⟩
        obtain ⟨y, hy, e⟩ := (Finset.mem_filter.mp hxL).2
        exact Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr e, inside x hxL hxI y hy e⟩⟩
      obtain ⟨A, ha, hc⟩ := coverR _ U 1 (by omega) near
      refine ⟨A, ?_, ?_⟩
      · intro x hx
        by_cases h : x = z
        · subst x
          exact Or.inr ⟨p, Finset.mem_union_left _ (hP (Finset.mem_singleton_self _)),
            (G.mem_neighborFinset _ _).mp hp⟩
        · exact liftDom Finset.subset_union_right (ha x (Finset.mem_erase.mpr ⟨h, hx⟩))
      · have := Finset.card_erase_add_one hz
        rw [Nat.div_one] at hc
        omega
    · refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
      intro P _
      obtain ⟨A, ha, hc⟩ := coverR (G := G) L U 2 (by omega)
        (fun z hz hi => le_of_not_gt (fun h => low ⟨z, hz, hi, h⟩))
      exact ⟨A, fun x hx => liftDom Finset.subset_union_right (ha x hx), by omega⟩
  refine ⟨Z, hZS, hZ, ?_⟩
  intro P hP hsing
  obtain ⟨A, hA, hc⟩ := cover P hP
  refine ⟨insert u A, Finset.mem_insert_self .., ?_, ?_⟩
  · intro x hx
    have huD : u ∈ P ∪ insert u A := Finset.mem_union_right _ (Finset.mem_insert_self ..)
    by_cases h : x ∈ insert u U
    · rcases Finset.mem_insert.mp h with rfl | hU'
      · exact Or.inl huD
      · exact Or.inr ⟨u, huD, ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hU').1).symm⟩
    have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨hx, h⟩
    by_cases h' : x ∈ L
    · exact liftDom (Finset.union_subset_union_right (Finset.subset_insert ..)) (hA _ h')
    have hs : G.neighborFinset x ⊆ S := by
      intro y hy
      have e := (G.mem_neighborFinset _ _).mp hy
      exact (hsep x hx y e).resolve_right (fun hyC =>
        h' (Finset.mem_filter.mpr ⟨hxR, y, hyC, e⟩))
    exact liftDom Finset.subset_union_left (Or.inr (hsing x hs))
  · have hR : R.card = C.card - (insert u U).card := Finset.card_sdiff_of_subset hsub
    have := Finset.card_le_card hsub
    have := Finset.card_insert_of_notMem huU
    have := Finset.card_insert_le u A
    have := Finset.card_le_card hL
    omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Retain the reserved vertices of S. At most one is reserved, and the
d-1 neighbors exchanged for a singleton can always be chosen outside it. -/
theorem cutSeedAt (S : Finset V) (u : V) (hd : 2 ≤ G.minDegree)
    (hs : G.minDegree ≤ 2 ∨ ∃ x, G.neighborFinset x ⊆ S)
    {Z : Finset V} (hZS : Z ⊆ S) (hz : Z.card ≤ 1) :
    ∃ P : Finset V, Dom G S P ∧ Z ⊆ P ∧ (G.neighborFinset u ⊆ S → u ∈ P) ∧
      (∀ x, G.neighborFinset x ⊆ S → ∃ y ∈ P, G.Adj x y) ∧
      P.card + G.minDegree ≤ S.card + 2 := by
  classical
  by_cases h : ∃ w, G.neighborFinset w ⊆ S ∧ (G.neighborFinset u ⊆ S → w = u)
  · obtain ⟨w, hw, hu⟩ := h
    have hle : G.minDegree - 1 ≤ (G.neighborFinset w \ Z).card := by
      have := degreeLower (G := G) w
      have := Finset.le_card_sdiff Z (G.neighborFinset w)
      omega
    obtain ⟨L, hL, hc⟩ := Finset.exists_subset_card_eq hle
    have hLN : L ⊆ G.neighborFinset w := fun _ hx => (Finset.mem_sdiff.mp (hL hx)).1
    have hLS := hLN.trans hw
    refine ⟨insert w (S \ L), ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy
      by_cases h : y ∈ L
      · exact Or.inr ⟨w, Finset.mem_insert_self .., ((G.mem_neighborFinset _ _).mp (hLN h)).symm⟩
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hy, h⟩))
    · intro z h
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨hZS h, fun h' => (Finset.mem_sdiff.mp (hL h')).2 h⟩)
    · intro h
      exact Finset.mem_insert.mpr (Or.inl (hu h).symm)
    · intro z h
      have hnot : ¬ G.neighborFinset z ⊆ L := by
        intro h'
        have := (degreeLower (G := G) z).trans (Finset.card_le_card h')
        omega
      obtain ⟨y, hy, hyL⟩ := Finset.not_subset.mp hnot
      exact ⟨y, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨h hy, hyL⟩),
        (G.mem_neighborFinset _ _).mp hy⟩
    · have := Finset.card_insert_le w (S \ L)
      have := Finset.card_sdiff_of_subset hLS
      have := Finset.card_le_card hLS
      omega
  · have hu : ¬ G.neighborFinset u ⊆ S := fun hu => h ⟨u, hu, fun _ => rfl⟩
    have hnone (x : V) (hx : G.neighborFinset x ⊆ S) : False :=
      h ⟨x, hx, fun he => (hu he).elim⟩
    have hsmall := hs.resolve_right (fun ⟨x, hx⟩ => hnone x hx)
    exact ⟨S, fun _ hx => Or.inl hx, hZS, fun h' => (hu h').elim,
      fun x hx => (hnone x hx).elim, by omega⟩

/-- Combine rooted choices, leaving the choice of the exceptional block local. -/
theorem seedAssembly [DecidableEq V] {ι : Type*} [Fintype ι]
    {S : Finset V} {C : ι → Finset V} (hcover : ∀ x : V, x ∈ S ∨ ∃ i, x ∈ C i)
    (hsep : ∀ i, ∀ x ∈ C i, ∀ y, G.Adj x y → y ∈ S ∨ y ∈ C i)
    (hdis : ∀ i j, ∀ x ∈ C i, x ∈ C j → i = j)
    (u : V) (hd : 2 ≤ G.minDegree)
    (hs : G.minDegree ≤ 2 ∨ ∃ x, G.neighborFinset x ⊆ S) :
    ∃ D : Finset V, u ∈ D ∧ dominates G D ∧
      D.card + G.minDegree ≤ S.card + (∑ i, (C i).card / 2) + 2 := by
  classical
  have ordinary (P : Finset V) (hp : ∀ x, G.neighborFinset x ⊆ S → ∃ y ∈ P, G.Adj x y)
      (i : ι) : ∃ A : Finset V, Dom G (C i) (P ∪ A) ∧ A.card ≤ (C i).card / 2 := by
    apply halfWithIsolates
    intro x hx hi
    apply hp
    intro y hy
    have e := (G.mem_neighborFinset _ _).mp hy
    exact (hsep i x hx y e).resolve_right (fun h => hi ⟨y, h, e⟩)
  obtain ⟨P, hP, hPu, hp, blocks⟩ : ∃ P : Finset V, Dom G S P ∧ (u ∈ S → u ∈ P) ∧
      P.card + G.minDegree ≤ S.card + 2 ∧
      ∀ i, ∃ A : Finset V, Dom G (C i) (P ∪ A) ∧ A.card ≤ (C i).card / 2 ∧
        (u ∈ C i → u ∈ P ∪ A) := by
    by_cases h : u ∈ S ∨ G.neighborFinset u ⊆ S
    · let Z := S ∩ {u}
      have hz : Z.card ≤ 1 :=
        (Finset.card_le_card (show Z ⊆ {u} from Finset.inter_subset_right)).trans_eq
          (Finset.card_singleton _)
      obtain ⟨P, hP, hZ, hPu, hsing, hp⟩ := cutSeedAt S u hd hs
        (show Z ⊆ S from Finset.inter_subset_left) hz
      have hu : u ∈ P := h.elim (fun h => hZ (Finset.mem_inter.mpr
        ⟨h, Finset.mem_singleton_self _⟩)) hPu
      refine ⟨P, hP, fun _ => hu, hp, ?_⟩
      intro i
      obtain ⟨A, ha, hc⟩ := ordinary P hsing i
      exact ⟨A, ha, hc, fun _ => Finset.mem_union_left _ hu⟩
    obtain ⟨hu, hu'⟩ := not_or.mp h
    obtain ⟨i, hi⟩ := (hcover u).resolve_left hu
    obtain ⟨Z, hz, hz', go⟩ := reserveOne hi hd (hsep i) hu'
    obtain ⟨P, hP, hZ, -, hsing, hp⟩ := cutSeedAt S u hd hs hz hz'
    refine ⟨P, hP, fun h => (hu h).elim, hp, ?_⟩
    intro j
    by_cases hji : j = i
    · subst j
      obtain ⟨A, hA, ha, hc⟩ := go P hZ hsing
      exact ⟨A, ha, hc, fun _ => Finset.mem_union_right _ hA⟩
    · obtain ⟨A, ha, hc⟩ := ordinary P hsing j
      exact ⟨A, ha, hc, fun hj => (hji (hdis j i u hj hi)).elim⟩
  choose A ha hsize hat using blocks
  let K := Finset.univ.biUnion A
  have inc (i : ι) : P ∪ A i ⊆ P ∪ K := Finset.union_subset_union_right
    (fun _ hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  refine ⟨P ∪ K, ?_, ?_, ?_⟩
  · rcases hcover u with hu | ⟨i, hi⟩
    · exact Finset.mem_union_left _ (hPu hu)
    · exact inc i (hat i hi)
  · intro x
    rcases hcover x with hx | ⟨i, hi⟩
    · exact liftDom Finset.subset_union_left (hP _ hx)
    · exact liftDom (inc i) (ha i x hi)
  · have hk : K.card ≤ ∑ i, (A i).card := Finset.card_biUnion_le
    have hsum := hk.trans (Finset.sum_le_sum fun i _ => hsize i)
    have := Finset.card_union_le P K
    omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Remaining configuration after choosing the two endpoints of an edge. -/
structure Frame (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (U I W : Finset V) : Prop where
  ht : G.CliqueFree 3
  hd : 3 ≤ G.minDegree
  edge : G.Adj u v
  hu : U.card + 2 = 2 * G.minDegree
  ho : I.card % 2 = 1
  he : W.card % 2 = 0
  hi : ∀ x ∈ I, G.neighborFinset x ⊆ U
  hw : ∀ x ∈ W, ∀ y, G.Adj x y → y ∈ U ∨ y ∈ W
  hn : ∀ x ∈ W, ∃ y ∈ W, G.Adj x y
  hpart : ∀ x : V, x = u ∨ x = v ∨ x ∈ U ∨ x ∈ I ∨ x ∈ W
  hside : ∀ p ∈ U, G.Adj u p ∨ G.Adj v p
  hright : ∀ p, G.Adj v p → p ≠ u → p ∈ U

omit [Fintype V] [DecidableRel G.Adj] in
def Target (G : SimpleGraph V) (u : V) (I W : Finset V) : Prop :=
  ∃ D : Finset V, u ∈ D ∧ dominates G D ∧ 2 * D.card ≤ 3 + I.card + W.card

variable {u v : V} {U I W : Finset V}

theorem Frame.finishShared (f : Frame G u v U I W) {A : Finset V}
    (hi : Dom G I A) (hw : Dom G W A)
    (hcost : 2 * A.card < I.card + W.card) : Target G u I W := by
  classical
  let D := insert u (insert v A)
  have huu : u ∈ D := Finset.mem_insert_self ..
  have hvv : v ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hab : A ⊆ D := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  refine ⟨D, huu, ?_, ?_⟩
  · intro y
    rcases f.hpart y with rfl | rfl | h | h | h
    · exact Or.inl huu
    · exact Or.inl hvv
    · rcases f.hside y h with a | b
      · exact Or.inr ⟨u, huu, a.symm⟩
      · exact Or.inr ⟨v, hvv, b.symm⟩
    · exact liftDom hab (hi _ h)
    · exact liftDom hab (hw _ h)
  · have : D.card ≤ (insert v A).card + 1 := Finset.card_insert_le _ _
    have := Finset.card_insert_le v (A)
    omega

theorem Frame.finish (f : Frame G u v U I W) {A B : Finset V}
    (hi : Dom G I A) (hw : Dom G W B)
    (hcost : 2 * A.card + 2 * B.card < I.card + W.card) : Target G u I W := by
  classical
  apply f.finishShared (A := A ∪ B)
  · exact fun x hx => liftDom Finset.subset_union_left (hi x hx)
  · exact fun x hx => liftDom Finset.subset_union_right (hw x hx)
  · have := Finset.card_union_le A B
    omega

theorem Frame.finishOne (f : Frame G u v U I W) {x : V} (hx : x ∈ I) {A : Finset V}
    (hxA : x ∈ A ∨ ∃ p ∈ A, G.Adj x p)
    (hw : Dom G W A) (hc : 2 * A.card ≤ W.card) : Target G u I W := by
  classical
  obtain ⟨B, hb, hB⟩ := coverPairs (I := I.erase x) f.hd f.hu
    (fun y hy => f.hi y (Finset.mem_erase.mp hy).2)
  have hi : Dom G I (B ∪ A) := by
    intro y hy
    by_cases h : y = x
    · subst y
      exact liftDom Finset.subset_union_right hxA
    · exact liftDom Finset.subset_union_left (hb y (Finset.mem_erase.mpr ⟨h, hy⟩))
  have hw' : Dom G W (B ∪ A) := fun y hy => liftDom Finset.subset_union_right (hw y hy)
  have hpair : 2 * (B ∪ A).card < I.card + W.card := by
    have := Finset.card_erase_add_one hx
    have := Finset.card_union_le B A
    have := f.ho
    omega
  exact f.finishShared hi hw' hpair

theorem highDegreeEdge {u v : V} (ht : G.CliqueFree 3)
    (hd : 3 ≤ G.minDegree) (e : G.Adj u v)
    (last : ∀ U I W, Frame G u v U I W → Target G u I W) :
    ∃ D : Finset V, u ∈ D ∧ dominates G D ∧ 2 * (D.card + G.minDegree) ≤ Fintype.card V + 4 := by
  classical
  let F := G.neighborFinset u ∪ G.neighborFinset v
  let U := (F.erase u).erase v
  let Y := Finset.univ \ F
  let W := Y.filter (fun x => ∃ y ∈ Y, G.Adj x y)
  let I := Y \ W
  have hf (p : V) : p ∈ F ↔ G.Adj u p ∨ G.Adj v p := by simp [F]
  have hFu : u ∈ F := (hf _).mpr (Or.inr e.symm)
  have hFv : v ∈ F.erase u := Finset.mem_erase.mpr ⟨e.ne.symm, (hf _).mpr (Or.inl e)⟩
  have hU : U.card + 2 = G.degree u + G.degree v := by
    have h1 := Finset.card_erase_add_one hFu
    have h2 : U.card + 1 = (F.erase u).card := Finset.card_erase_add_one hFv
    have h3 : F.card = G.degree u + G.degree v := edgeBound ht e
    omega
  have hu : 2 * G.minDegree ≤ U.card + 2 := by
    have := G.minDegree_le_degree u
    have := G.minDegree_le_degree v
    omega
  have horder : I.card + W.card + (U.card + 2) = Fintype.card V := by
    have hsub : W ⊆ Y := Finset.filter_subset _ _
    have h1 : I.card = Y.card - W.card := Finset.card_sdiff_of_subset hsub
    have h2 := Finset.card_le_card hsub
    have h3 : Y.card = Fintype.card V - F.card := by
      simpa only [Finset.card_univ] using Finset.card_sdiff_of_subset (Finset.subset_univ F)
    have h4 := Finset.card_le_univ F
    have h5 : F.card = G.degree u + G.degree v := edgeBound ht e
    omega
  have hc (x : V) (hx : x ∈ Y) (y : V) (e' : G.Adj x y) : y ∈ U ∨ y ∈ Y := by
    by_cases h : y ∈ F
    · have hn := (Finset.mem_sdiff.mp hx).2
      have a : y ≠ v := fun heq => hn ((hf x).mpr (Or.inr (heq ▸ e'.symm)))
      have b : y ≠ u := fun heq => hn ((hf x).mpr (Or.inl (heq ▸ e'.symm)))
      exact Or.inl (Finset.mem_erase.mpr ⟨a, Finset.mem_erase.mpr ⟨b, h⟩⟩)
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
  have hi (x : V) (hx : x ∈ I) : G.neighborFinset x ⊆ U := by
    obtain ⟨hxY, hxW⟩ := Finset.mem_sdiff.mp hx
    intro y hy
    have e' := (G.mem_neighborFinset _ _).mp hy
    exact (hc x hxY y e').resolve_right (fun hyY => hxW (Finset.mem_filter.mpr ⟨hxY, y, hyY, e'⟩))
  have hw (x : V) (hx : x ∈ W) (y : V) (e' : G.Adj x y) : y ∈ U ∨ y ∈ W := by
    have hxY := (Finset.mem_filter.mp hx).1
    exact (hc x hxY y e').imp_right (fun hy => Finset.mem_filter.mpr ⟨hy, x, hxY, e'.symm⟩)
  have hn : ∀ x ∈ W, ∃ y ∈ W, G.Adj x y := by
    intro x hx
    obtain ⟨hxY, y, hy, e'⟩ := Finset.mem_filter.mp hx
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, x, hxY, e'.symm⟩, e'⟩
  have hpart (x : V) : x = u ∨ x = v ∨ x ∈ U ∨ x ∈ I ∨ x ∈ W := by
    simp only [I, Y, U, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ]
    tauto
  have hside (p : V) (hp : p ∈ U) : G.Adj u p ∨ G.Adj v p :=
    (hf p).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have hright (p : V) (h : G.Adj v p) (hp : p ≠ u) : p ∈ U :=
    Finset.mem_erase.mpr ⟨h.ne.symm, Finset.mem_erase.mpr ⟨hp, (hf p).mpr (Or.inr h)⟩⟩
  by_cases hex : U.card + 2 = 2 * G.minDegree ∧ I.card % 2 = 1 ∧ W.card % 2 = 0
  · obtain ⟨D, huD, hD, hsize⟩ := last U I W
      ⟨ht, hd, e, hex.1, hex.2.1, hex.2.2, hi, hw, hn, hpart, hside, hright⟩
    exact ⟨D, huD, hD, by omega⟩
  obtain ⟨A, -, ha, hA⟩ := pairCover I U (fun x => G.neighborFinset x) G.minDegree
    (by omega) hi (fun x _ => degreeLower x)
  obtain ⟨B, -, hb, hB⟩ := half W hn
  let D := insert u (insert v (A ∪ B))
  have huu : u ∈ D := Finset.mem_insert_self ..
  have hvv : v ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hab : A ∪ B ⊆ D := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  refine ⟨D, huu, ?_, ?_⟩
  · intro x
    rcases hpart x with rfl | rfl | h | h | h
    · exact Or.inl huu
    · exact Or.inl hvv
    · rcases hside x h with a | b
      · exact Or.inr ⟨u, huu, a.symm⟩
      · exact Or.inr ⟨v, hvv, b.symm⟩
    · obtain ⟨p, hp, e'⟩ := ha x h
      exact Or.inr ⟨p, hab (Finset.mem_union_left _ hp), (G.mem_neighborFinset _ _).mp e'⟩
    · exact liftDom (Finset.subset_union_right.trans hab) (hb _ h)
  · have : D.card ≤ (insert v (A ∪ B)).card + 1 := Finset.card_insert_le _ _
    have := Finset.card_insert_le v (A ∪ B)
    have := Finset.card_union_le A B
    let q := U.card / G.minDegree
    have hdiv : q * G.minDegree ≤ U.card := Nat.div_mul_le_self _ _
    by_cases hq : q ≤ 1
    · omega
    · have hq' : q = q - 2 + 2 := by omega
      have heq : q * G.minDegree = (q - 2) * G.minDegree + 2 * G.minDegree := by
        rw [← Nat.add_mul, ← hq']
      have := Nat.mul_le_mul_left (q - 2) hd
      omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V} {U I W : Finset V}

theorem Frame.common (f : Frame G u v U I W)
    {x : V} (hx : x ∈ I) {y z : V}
    (hy : ∀ p, G.Adj y p → p ∈ U ∨ p = z) :
    ∃ p ∈ U, G.Adj x p ∧ G.Adj y p := by
  classical
  have hs : (G.neighborFinset y).erase z ⊆ U := by
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    exact (hy p ((G.mem_neighborFinset _ _).mp hm)).resolve_right hne
  obtain ⟨p, hpx, hpy⟩ := intersectBig (f.hi x hx) hs (by
    have := f.hu
    have := degreeLower (G := G) x
    have := degreeLower (G := G) y
    rw [Finset.card_erase_eq_ite]
    split <;> omega)
  exact ⟨p, f.hi x hx hpx, (G.mem_neighborFinset _ _).mp hpx,
    (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hpy).2⟩

theorem Frame.tight (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    {A : Finset V} (hA : Dom G W A) : W.card ≤ 2 * A.card := by
  obtain ⟨B, hb, hB⟩ := coverPairs f.hd f.hu f.hi
  by_contra h
  have := f.he
  exact bad (f.finish hb hA (by omega))

/-- An exchange with one isolated vertex forces all nonisolates to be paired.
This bypasses the classification of equality in the half-order bound. -/
theorem Frame.paired (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    (a : V) (ha : a ∈ W) (b : V) (hb : b ∈ W) (eab : G.Adj a b) :
    ∀ t ∈ W, G.Adj a t → t = b := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < I.card by have := f.ho; omega)
  let L (w : V) := G.neighborFinset w ∩ W
  have mem (w p : V) : p ∈ L w ↔ G.Adj w p ∧ p ∈ W := by simp [L]
  have del (w : V) (hw : w ∈ W) (p : V) (hxp : G.Adj x p) (hwp : G.Adj w p) :
      ∃ z ∈ W, G.Adj z w ∧ ∀ t ∈ W, G.Adj z t → t = w := by
    by_contra h
    have hn : ∀ z ∈ W.erase w, ∃ t ∈ W.erase w, G.Adj z t := by
      intro z hz
      obtain ⟨-, hzW⟩ := Finset.mem_erase.mp hz
      by_contra hno
      have hall (t : V) (ht : t ∈ W) (e : G.Adj z t) : t = w := by
        by_contra htw
        exact hno ⟨t, Finset.mem_erase.mpr ⟨htw, ht⟩, e⟩
      obtain ⟨t, ht, e⟩ := f.hn z hzW
      exact h ⟨z, hzW, hall t ht e ▸ e, hall⟩
    obtain ⟨A, -, hA, hs⟩ := half _ hn
    apply bad
    refine f.finishOne hx (A := insert p A) (Or.inr ⟨p, Finset.mem_insert_self .., hxp⟩) ?_ ?_
    · intro t ht
      by_cases he : t = w
      · exact Or.inr ⟨p, Finset.mem_insert_self .., he.symm ▸ hwp⟩
      · exact liftDom (Finset.subset_insert ..) (hA t (Finset.mem_erase.mpr ⟨he, ht⟩))
    · have := Finset.card_erase_add_one hw
      have := Finset.card_insert_le p A
      have := f.he
      omega
  have leaf (z : V) (hz : z ∈ W) (w : V) (hw : w ∈ W) (e : G.Adj z w)
      (h : ∀ t ∈ W, G.Adj z t → t = w) : ∀ t ∈ W, G.Adj w t → t = z := by
    obtain ⟨p, -, hxp, hzp⟩ := f.common (z := w) hx
      (fun t ht => (f.hw z hz t ht).imp_right (fun h' => h t h' ht))
    obtain ⟨t, ht, et, ht'⟩ := del z hz p hxp hzp
    have etw := h t ht et.symm
    exact etw ▸ ht'
  have distant (w : V) (hw : w ∈ W) (h : 2 ≤ (L w).card) :
      Disjoint (G.neighborFinset w) (G.neighborFinset x) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨z, hz, e, hall⟩ := del w hw p ((G.mem_neighborFinset _ _).mp hp')
      ((G.mem_neighborFinset _ _).mp hp)
    have hs : L w ⊆ {z} := by
      intro t ht
      obtain ⟨e', ht'⟩ := (mem w t).mp ht
      exact Finset.mem_singleton.mpr (leaf z hz w hw e hall t ht' e')
    have := Finset.card_le_card hs
    rw [Finset.card_singleton] at this
    omega
  have upper (w : V) (hw : w ∈ W) : (L w).card ≤ 2 := by
    by_contra h
    let F := insert w (L w)
    let R := W \ F
    have sub : F ⊆ W := Finset.insert_subset hw Finset.inter_subset_right
    have hxL : w ∉ L w := fun h => ((mem w w).mp h).1.ne rfl
    have hi (z : V) (hz : z ∈ R) (hno : ¬ ∃ t ∈ R, G.Adj z t) :
        2 ≤ (G.neighborFinset z ∩ L w).card := by
      obtain ⟨hzW, hzF⟩ := Finset.mem_sdiff.mp hz
      have hzw : z ≠ w := fun he => hzF (he.symm ▸ Finset.mem_insert_self ..)
      have subset (t : V) (ht : t ∈ W) (e : G.Adj z t) : t ∈ G.neighborFinset z ∩ L w := by
        refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr e, ?_⟩
        have htF : t ∈ F := by
          by_contra h'
          exact hno ⟨t, Finset.mem_sdiff.mpr ⟨ht, h'⟩, e⟩
        rcases Finset.mem_insert.mp htF with rfl | htL
        · exact (hzF (Finset.mem_insert_of_mem ((mem _ _).mpr ⟨e.symm, hzW⟩))).elim
        · exact htL
      obtain ⟨t, ht, e⟩ := f.hn z hzW
      have ht' := subset t ht e
      have et := ((mem w t).mp (Finset.mem_inter.mp ht').2).1
      by_contra hn'
      have all (y : V) (hy : y ∈ W) (e' : G.Adj z y) : y = t := by
        by_contra hy'
        have := Finset.one_lt_card.mpr ⟨y, subset y hy e', t, ht', hy'⟩
        omega
      exact hzw (leaf z hzW t ht e all w hw et.symm).symm
    obtain ⟨A, hA, hs⟩ := coverR R (L w) 2 (by omega) hi
    have hd : Dom G W (insert w A) := by
      intro t ht
      by_cases hf : t ∈ F
      · rcases Finset.mem_insert.mp hf with rfl | hL
        · exact Or.inl (Finset.mem_insert_self ..)
        · exact Or.inr ⟨w, Finset.mem_insert_self .., ((mem w t).mp hL).1.symm⟩
      · exact liftDom (Finset.subset_insert ..) (hA t (Finset.mem_sdiff.mpr ⟨ht, hf⟩))
    have := f.tight bad hd
    have hc : R.card = W.card - F.card := Finset.card_sdiff_of_subset sub
    have hf : F.card = (L w).card + 1 := Finset.card_insert_of_notMem hxL
    have := Finset.card_le_card sub
    have := Finset.card_insert_le w A
    omega
  intro t ht et
  by_contra hne
  have da : 2 ≤ (L a).card := Finset.one_lt_card.mpr
    ⟨t, (mem _ _).mpr ⟨et, ht⟩, b, (mem _ _).mpr ⟨eab, hb⟩, hne⟩
  have db : 2 ≤ (L b).card := by
    by_contra h
    have hall (y : V) (hy : y ∈ W) (e : G.Adj b y) : y = a := by
      by_contra hne'
      have := Finset.one_lt_card.mpr ⟨y, (mem _ _).mpr ⟨e, hy⟩, a,
        (mem _ _).mpr ⟨eab.symm, ha⟩, hne'⟩
      omega
    exact hne (leaf b hb a ha eab.symm hall t ht et)
  have hd := Finset.disjoint_union_left.mpr ⟨distant a ha da, distant b hb db⟩
  have hsub : (G.neighborFinset a ∪ G.neighborFinset b) ∪ G.neighborFinset x ⊆
      U ∪ (L a ∪ L b) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_union.mp hp with h | h
      · have e := (G.mem_neighborFinset _ _).mp h
        exact Finset.mem_union.mpr ((f.hw a ha p e).imp_right
          (fun h' => Finset.mem_union_left _ ((mem _ _).mpr ⟨e, h'⟩)))
      · have e := (G.mem_neighborFinset _ _).mp h
        exact Finset.mem_union.mpr ((f.hw b hb p e).imp_right
          (fun h' => Finset.mem_union_right _ ((mem _ _).mpr ⟨e, h'⟩)))
    · exact Finset.mem_union_left _ (f.hi x hx hp)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint hd, edgeBound f.ht eab] at hle
  have := Finset.card_union_le (L a) (L b)
  have := upper a ha
  have := upper b hb
  have := G.minDegree_le_degree a
  have := G.minDegree_le_degree b
  have := degreeLower (G := G) x
  have := f.hd
  have := f.hu
  omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V} {U I W : Finset V}

theorem Frame.only (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    {a b : V} (ha : a ∈ W) (hb : b ∈ W) (e : G.Adj a b) :
    ∀ p, G.Adj a p → p ∈ U ∨ p = b := by
  intro p ep
  exact (f.hw a ha p ep).imp_right (fun hp => f.paired bad a ha b hb e p hp ep)

theorem Frame.chooseEdge (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    {R : Finset V} (hR : R.Nonempty) (hs : R ⊆ W)
    (hn : ∀ a ∈ R, ∃ b ∈ R, G.Adj a b) {p : V} (hp : p ∈ U) :
    ∃ a ∈ R, ∃ b ∈ R, G.Adj a b ∧ G.Adj a p := by
  classical
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb, e⟩ := hn a ha
  rcases edgeComplete f.ht f.hu e (f.only bad (hs ha) (hs hb) e)
      (f.only bad (hs hb) (hs ha) e.symm) p hp with h | h
  · exact ⟨a, ha, b, hb, e, h⟩
  · exact ⟨b, hb, a, ha, e.symm, h⟩

theorem Frame.removeEdge [DecidableEq V] (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    {R : Finset V} (hs : R ⊆ W) (hn : ∀ x ∈ R, ∃ y ∈ R, G.Adj x y)
    {a b : V} (ha : a ∈ R) (hb : b ∈ R) (e : G.Adj a b) :
    ((R.erase a).erase b).card + 2 = R.card ∧
      ∀ x ∈ (R.erase a).erase b, ∃ y ∈ (R.erase a).erase b, G.Adj x y := by
  constructor
  · have := Finset.card_erase_add_one ha
    have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨e.ne.symm, hb⟩)
    omega
  · intro x hx
    obtain ⟨hxb, hxa'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hxa, hxR⟩ := Finset.mem_erase.mp hxa'
    obtain ⟨y, hy, exy⟩ := hn x hxR
    have hya : y ≠ a := by
      intro h
      subst y
      exact hxb (f.paired bad a (hs ha) b (hs hb) e x (hs hxR) exy.symm)
    have hyb : y ≠ b := by
      intro h
      subst y
      exact hxa (f.paired bad b (hs hb) a (hs ha) e.symm x (hs hxR) exy.symm)
    exact ⟨y, Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, hy⟩⟩, exy⟩

theorem Frame.opposite [DecidableEq V] (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    {a b p : V} (ha : a ∈ W) (hb : b ∈ W) (e : G.Adj a b) (ep : G.Adj a p) :
    (G.neighborFinset b).erase a ⊆ U.erase p ∧
      G.minDegree ≤ ((G.neighborFinset b).erase a).card + 1 := by
  constructor
  · intro q hq
    obtain ⟨hqa, hq'⟩ := Finset.mem_erase.mp hq
    have eb := (G.mem_neighborFinset _ _).mp hq'
    exact Finset.mem_erase.mpr ⟨fun he => noTriangle f.ht e ep (he ▸ eb),
      (f.only bad hb ha e.symm q eb).resolve_right hqa⟩
  · have := Finset.card_erase_add_one ((G.mem_neighborFinset b a).mpr e.symm)
    have := degreeLower (G := G) b
    omega

theorem Frame.atMostOneEdge (f : Frame G u v U I W) (bad : ¬ Target G u I W) :
    W.card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < I.card by have := f.ho; omega)
  obtain ⟨p, hpx⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset x).card from lt_of_lt_of_le
      (by have := f.hd; omega) (degreeLower x))
  have hp := f.hi x hx hpx
  obtain ⟨a, ha, b, hb, e, ep⟩ := f.chooseEdge bad (Finset.card_pos.mp (by omega))
    (Finset.Subset.refl W) f.hn hp
  let R := (W.erase a).erase b
  obtain ⟨hc, hn⟩ := f.removeEdge bad (Finset.Subset.refl W) f.hn ha hb e
  have hs : R ⊆ W := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  obtain ⟨c, hcR, d, hdR, e', ep'⟩ := f.chooseEdge bad (Finset.card_pos.mp (by unfold R; omega))
    hs hn hp
  obtain ⟨hc', hn'⟩ := f.removeEdge bad hs hn hcR hdR e'
  obtain ⟨A, -, hA, hsize⟩ := half _ hn'
  obtain ⟨h1, h1'⟩ := f.opposite bad ha hb e ep
  obtain ⟨h2, h2'⟩ := f.opposite bad (hs hcR) (hs hdR) e' ep'
  obtain ⟨q, hqb, hqd⟩ := intersectBig h1 h2 (by
    have := f.hu
    have := Finset.card_erase_add_one hp
    omega)
  have eb := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hqb).2
  have ed := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hqd).2
  let D := insert p (insert q A)
  have hpD : p ∈ D := Finset.mem_insert_self ..
  have hqD : q ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  apply bad
  refine f.finishOne hx (Or.inr ⟨p, hpD, (G.mem_neighborFinset _ _).mp hpx⟩) ?_ ?_
  · intro y hy
    by_cases ya : y = a
    · exact Or.inr ⟨p, hpD, ya.symm ▸ ep⟩
    by_cases yb : y = b
    · exact Or.inr ⟨q, hqD, yb.symm ▸ eb⟩
    by_cases yc : y = c
    · exact Or.inr ⟨p, hpD, yc.symm ▸ ep'⟩
    by_cases yd : y = d
    · exact Or.inr ⟨q, hqD, yd.symm ▸ ed⟩
    have hyR : y ∈ R := Finset.mem_erase.mpr ⟨yb, Finset.mem_erase.mpr ⟨ya, hy⟩⟩
    exact liftDom (fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      (hA y (Finset.mem_erase.mpr ⟨yd, Finset.mem_erase.mpr ⟨yc, hyR⟩⟩))
  · have : D.card ≤ (insert q A).card + 1 := Finset.card_insert_le _ _
    have := Finset.card_insert_le q A
    change R.card + 2 = W.card at hc
    omega

theorem Frame.edgeMany (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    (hw : W.card = 2) (hi : 1 < I.card) : False := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hi
  obtain ⟨A, ha, hA, hc⟩ := pairCover (I.erase x) U (fun z => G.neighborFinset z)
    G.minDegree (by have := f.hd; omega)
    (fun z hz => f.hi z (Finset.mem_erase.mp hz).2) (fun z _ => degreeLower z)
  obtain ⟨p, hp, -⟩ := hA y (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
  obtain ⟨a, haW, b, hbW, e, ep⟩ := f.chooseEdge bad (Finset.card_pos.mp (by omega))
    (Finset.Subset.refl W) f.hn (ha hp)
  obtain ⟨q, -, hxq, hbq⟩ := f.common hx (f.only bad hbW haW e.symm)
  apply bad
  refine f.finishShared (A := insert q A) ?_ ?_ ?_
  · intro z hz
    by_cases h : z = x
    · exact Or.inr ⟨q, Finset.mem_insert_self .., h.symm ▸ hxq⟩
    obtain ⟨w, hw', e'⟩ := hA z (Finset.mem_erase.mpr ⟨h, hz⟩)
    exact Or.inr ⟨w, Finset.mem_insert_of_mem hw', (G.mem_neighborFinset _ _).mp e'⟩
  · have heq : W = {a, b} := (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset haW (Finset.singleton_subset_iff.mpr hbW)) (by
        rw [Finset.card_pair e.ne, hw])).symm
    intro z hz
    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inr ⟨p, Finset.mem_insert_of_mem hp, ep⟩
    · exact Or.inr ⟨q, Finset.mem_insert_self .., hbq⟩
  · have : U.card / G.minDegree < 2 :=
      (Nat.div_lt_iff_lt_mul (by have := f.hd; omega)).mpr (by have := f.hu; omega)
    have := f.ho
    have := Finset.card_erase_add_one hx
    have := Finset.card_insert_le q A
    omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V} {U I W : Finset V}

/-- A vertex of U sees at most one endpoint of the original edge. -/
theorem Frame.capacity [DecidableEq V] (f : Frame G u v U I W)
    {p : V} {L : Finset V} (hL : ∀ q ∈ L, ¬ G.Adj p q) :
    G.minDegree ≤ (U \ L).card + (I.filter (fun x => G.Adj x p)).card +
      (W.filter (fun x => G.Adj x p)).card + 1 := by
  let J := I.filter (fun x => G.Adj x p)
  let K := W.filter (fun x => G.Adj x p)
  let A := ((U \ L) ∪ J) ∪ K
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, (x = u ∨ x = v) → G.Adj p x → x = a := by
    by_cases h : G.Adj p u
    · refine ⟨u, ?_⟩
      rintro x (rfl | rfl) e
      · rfl
      · exact (noTriangle f.ht h e f.edge).elim
    · refine ⟨v, ?_⟩
      rintro x (rfl | rfl) e
      · exact (h e).elim
      · rfl
  have hs : G.neighborFinset p ⊆ insert a A := by
    intro x hx
    have e := (G.mem_neighborFinset _ _).mp hx
    rcases f.hpart x with h | h | h | h | h
    · exact Finset.mem_insert.mpr (Or.inl (ha x (Or.inl h) e))
    · exact Finset.mem_insert.mpr (Or.inl (ha x (Or.inr h) e))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨h, fun h' => hL x h' e⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨h, e.symm⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, e.symm⟩))
  calc
    _ ≤ (insert a A).card := (degreeLower p).trans (Finset.card_le_card hs)
    _ ≤ A.card + 1 := Finset.card_insert_le _ _
    _ ≤ _ := Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _

theorem Frame.twoAtMost (f : Frame G u v U I W) (bad : ¬ Target G u I W) (p : V) :
    (I.filter (fun x => G.Adj x p)).card ≤ 2 := by
  classical
  by_contra h
  obtain ⟨J, hj, hJ⟩ := Finset.exists_subset_card_eq
    (show 3 ≤ (I.filter (fun x => G.Adj x p)).card by omega)
  have hs : J ⊆ I := hj.trans (Finset.filter_subset _ _)
  obtain ⟨A, ha, hA⟩ := coverPairs (I := I \ J) f.hd f.hu
    (fun x hx => f.hi x (Finset.mem_sdiff.mp hx).1)
  obtain ⟨B, -, hb, hB⟩ := half W f.hn
  apply bad
  refine f.finish (A := insert p A) ?_ hb ?_
  · intro x hx
    by_cases h : x ∈ J
    · exact Or.inr ⟨p, Finset.mem_insert_self .., (Finset.mem_filter.mp (hj h)).2⟩
    · exact liftDom (Finset.subset_insert ..) (ha x (Finset.mem_sdiff.mpr ⟨hx, h⟩))
  · have := Finset.card_sdiff_of_subset hs
    have := Finset.card_le_card hs
    have := Finset.card_insert_le p A
    have := f.ho
    omega

theorem Frame.noEdgesMany (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    (hw : W.card = 0) (hi : 1 < I.card) : False := by
  classical
  let J (p : V) := I.filter (fun x => G.Adj x p)
  let T := U.filter (fun p => 2 ≤ (J p).card)
  have count : I.card * G.minDegree ≤ U.card + T.card := calc
    _ = ∑ _x ∈ I, G.minDegree := by simp
    _ ≤ ∑ x ∈ I, (G.neighborFinset x).card := Finset.sum_le_sum (fun x _ => degreeLower x)
    _ = ∑ x ∈ I, ∑ p ∈ U, if G.Adj x p then 1 else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_boole, Nat.cast_id]
      have he : G.neighborFinset x = U.filter (G.Adj x) := by
        ext p
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨f.hi x hx h, (G.mem_neighborFinset _ _).mp h⟩,
          fun h => (G.mem_neighborFinset _ _).mpr h.2⟩
      rw [he]
    _ = ∑ p ∈ U, (J p).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Finset.sum_boole, Nat.cast_id, J]
    _ ≤ ∑ p ∈ U, (1 + if 2 ≤ (J p).card then 1 else 0) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hle : (J p).card ≤ 2 := f.twoAtMost bad p
      split <;> omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole]; simp [T]
  have hsub : T ⊆ U := Finset.filter_subset _ _
  have hT := Finset.card_le_card hsub
  have hu := f.hu
  have ho := f.ho
  have h3 : I.card = 3 := by
    by_contra h
    have := Nat.mul_le_mul_right G.minDegree (show 4 ≤ I.card by omega)
    omega
  rw [h3] at count
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hL (q : V) (hq : q ∈ T) : ¬ G.Adj p q := by
    have hp2 : 2 ≤ (J p).card := (Finset.mem_filter.mp hp).2
    have hq2 : 2 ≤ (J q).card := (Finset.mem_filter.mp hq).2
    obtain ⟨x, hxp, hxq⟩ := intersectBig (show J p ⊆ I from Finset.filter_subset _ _)
      (show J q ⊆ I from Finset.filter_subset _ _) (by omega)
    exact noTriangle f.ht (Finset.mem_filter.mp hxp).2 (Finset.mem_filter.mp hxq).2
  have hle := f.capacity hL
  have := Finset.card_sdiff_of_subset hsub
  have := f.twoAtMost bad p
  have := Finset.card_le_card (Finset.filter_subset (fun x => G.Adj x p) W)
  omega
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V} {U I W : Finset V}

/-- Cover a remaining edge and a possible extra vertex on the second side. -/
theorem Frame.finishSmall (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    {T : Finset V} (hs : T ⊆ U) (ht : T.card ≤ W.card / 2) :
    ∃ A : Finset V, Dom G W A ∧ Dom G T A ∧ 2 * A.card ≤ W.card := by
  classical
  have hw := f.atMostOneEdge bad
  have he := f.he
  by_cases hz : W.card = 0
  · have ht0 : T.card = 0 := by omega
    rw [Finset.card_eq_zero] at ht0 hz
    exact ⟨∅, fun x hx => (Finset.notMem_empty x (hz ▸ hx)).elim,
      fun x hx => (Finset.notMem_empty x (ht0 ▸ hx)).elim, by simp⟩
  have hw2 : W.card = 2 := by omega
  obtain ⟨p, hp, heq⟩ : ∃ p ∈ U, ∀ q ∈ T, q = p := by
    by_cases h : T.Nonempty
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, hs hp, fun q hq => Finset.card_le_one.mp (by omega : T.card ≤ 1) q hq p hp⟩
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < U.card by
        have := f.hd; have := f.hu; omega)
      exact ⟨p, hp, fun q hq => (h ⟨q, hq⟩).elim⟩
  obtain ⟨a, ha, b, hb, e, ep⟩ := f.chooseEdge bad (Finset.card_pos.mp (by omega))
    (Finset.Subset.refl W) f.hn hp
  have hW : W = {a, b} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) (by
      rw [Finset.card_pair e.ne, hw2])).symm
  refine ⟨{a}, ?_, ?_, by rw [Finset.card_singleton]; omega⟩
  · intro x hx
    rw [hW, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl (Finset.mem_singleton_self _)
    · exact Or.inr ⟨_, Finset.mem_singleton_self _, e.symm⟩
  · intro x hx
    exact Or.inr ⟨a, Finset.mem_singleton_self _, (heq x hx).symm ▸ ep.symm⟩

/-- If there is just one isolate, replace the second endpoint by it.
A common neighbor bounds the number left uncovered on the second side. -/
theorem Frame.tiny (f : Frame G u v U I W) (bad : ¬ Target G u I W)
    (hi : I.card = 1) : False := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  let B := (G.neighborFinset v).erase u
  let X := G.neighborFinset x
  let T := B \ X
  have hb : B ⊆ U := by
    intro q hq
    obtain ⟨hne, h⟩ := Finset.mem_erase.mp hq
    exact f.hright q ((G.mem_neighborFinset _ _).mp h) hne
  have hX : X ⊆ U := f.hi x hx
  have hxsize : G.minDegree ≤ X.card := degreeLower x
  have hbsize : G.minDegree ≤ B.card + 1 := by
    have h : B.card + 1 = (G.neighborFinset v).card :=
      Finset.card_erase_add_one ((G.mem_neighborFinset _ _).mpr f.edge.symm)
    exact h.symm ▸ degreeLower v
  have hu := f.hu
  obtain ⟨p, hpB, hpX⟩ := intersectBig hb hX (by omega)
  have hpv := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hpB).2
  have hpx := (G.mem_neighborFinset _ _).mp hpX
  have hdis : Disjoint X T := Finset.disjoint_left.mpr (fun {_} h h' => (Finset.mem_sdiff.mp h').2 h)
  have htU : T ⊆ U := fun _ h => hb (Finset.mem_sdiff.mp h).1
  have ha (q : V) (hq : q ∈ X ∪ T) : ¬ G.Adj p q := by
    rcases Finset.mem_union.mp hq with h | h
    · exact noTriangle f.ht hpx ((G.mem_neighborFinset _ _).mp h)
    · exact noTriangle f.ht hpv
        ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2)
  have hcap := f.capacity ha
  have hsub := Finset.union_subset hX htU
  have hsize := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdis] at hcap
  rw [Finset.card_union_of_disjoint hdis] at hsize
  have h1 := Finset.card_le_card (Finset.filter_subset (fun y => G.Adj y p) I)
  have h2 : (W.filter (fun y => G.Adj y p)).card ≤ W.card / 2 := by
    have hw := f.atMostOneEdge bad
    have he := f.he
    have sub := Finset.filter_subset (fun y => G.Adj y p) W
    have hle := Finset.card_le_card sub
    by_contra h
    have heq := Finset.eq_of_subset_of_card_le sub (by omega)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
    obtain ⟨z, hz, eyz⟩ := f.hn y hy
    have hp (w : V) (hw : w ∈ W) : G.Adj w p :=
      (Finset.mem_filter.mp (show w ∈ W.filter (fun y => G.Adj y p) by rw [heq]; exact hw)).2
    exact noTriangle f.ht eyz (hp y hy) (hp z hz)
  have ht : T.card ≤ W.card / 2 := by omega
  obtain ⟨A, hAW, hAT, hc⟩ := f.finishSmall bad htU ht
  let D := insert u (insert x A)
  have huD : u ∈ D := Finset.mem_insert_self ..
  have hxD : x ∈ D := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hAD : A ⊆ D := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  apply bad
  refine ⟨D, huD, ?_, ?_⟩
  · intro y
    by_cases h : y = u
    · exact Or.inl (h.symm ▸ huD)
    rcases f.hpart y with e | rfl | h' | h' | h'
    · exact (h e).elim
    · exact Or.inr ⟨u, huD, f.edge.symm⟩
    · rcases f.hside y h' with e | e
      · exact Or.inr ⟨u, huD, e.symm⟩
      · by_cases hy : y ∈ X
        · exact Or.inr ⟨x, hxD, ((G.mem_neighborFinset _ _).mp hy).symm⟩
        · have hyB : y ∈ B := Finset.mem_erase.mpr ⟨h, (G.mem_neighborFinset _ _).mpr e⟩
          exact liftDom hAD (hAT y (Finset.mem_sdiff.mpr ⟨hyB, hy⟩))
    · have heq := Finset.card_le_one.mp (show I.card ≤ 1 by omega) y h' x hx
      exact Or.inl (heq.symm ▸ hxD)
    · exact liftDom hAD (hAW y h')
  · have : D.card ≤ (insert x A).card + 1 := Finset.card_insert_le _ _
    have := Finset.card_insert_le x A
    omega

theorem Frame.solve (f : Frame G u v U I W) : Target G u I W := by
  by_contra bad
  have hw := f.atMostOneEdge bad
  have he := f.he
  have ho := f.ho
  by_cases h : I.card = 1
  · exact f.tiny bad h
  by_cases h' : W.card = 2
  · exact f.edgeMany bad h' (by omega)
  exact f.noEdgesMany bad (by omega) (by omega)
end

section
variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The deficiency branch, with no hypotheses about a separator or about its components. -/
theorem deficientAt (u : V) (hn : 3 ≤ Fintype.card V) (hc : G.Connected) (ht : G.CliqueFree 3)
    (m : ℕ) (hdef : 2 * m + 2 ≤ Fintype.card V)
    (hmax : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m) :
    ∃ D : Finset V, u ∈ D ∧ dominates G D ∧ D.card + G.minDegree ≤ m + 2 := by
  classical
  obtain ⟨S, ι, inst, C, hcover, hne, hsep, hdis, hk, hsum⟩ := matchingCut m hdef hmax
  have addOne (D : Finset V) (hD : dominates G D) (hs : D.card + G.minDegree ≤ m + 1) :
      ∃ A : Finset V, u ∈ A ∧ dominates G A ∧ A.card + G.minDegree ≤ m + 2 :=
    ⟨insert u D, Finset.mem_insert_self ..,
      fun x => liftDom (Finset.subset_insert ..) (hD x), by have := Finset.card_insert_le u D; omega⟩
  by_cases hsmall : G.minDegree ≤ 1
  · have hblock (i : ι) : ∃ A : Finset V, Dom G (C i) (S ∪ A) ∧
        A.card + 0 * ((C i).card % 2) ≤ (C i).card / 2 := by
      rw [Nat.zero_mul]
      apply halfWithIsolates
      intro x hx hi
      obtain ⟨y, e⟩ := noIsolates hn hc x
      exact ⟨y, (hsep i x hx y e).resolve_right (fun h => hi ⟨y, h, e⟩), e⟩
    obtain ⟨D, hD, hcost⟩ := assembleDom hcover S (fun _ hx => Or.inl hx) 0 hblock
    rw [Nat.zero_mul] at hcost
    exact addOne D hD (by omega)
  by_cases hs : G.minDegree ≤ 2 ∨ ∃ x, G.neighborFinset x ⊆ S
  · obtain ⟨D, hu, hD, hc⟩ := seedAssembly hcover hsep hdis u (by omega) hs
    exact ⟨D, hu, hD, by omega⟩
  have hd : 3 ≤ G.minDegree := by have := not_or.mp hs |>.1; omega
  have hni (i : ι) (x : V) (hx : x ∈ C i) : ∃ y ∈ C i, G.Adj x y := by
    by_contra h
    apply hs
    refine Or.inr ⟨x, ?_⟩
    intro y hy
    have e := (G.mem_neighborFinset _ _).mp hy
    exact (hsep i x hx y e).resolve_right (fun hy => h ⟨y, hy, e⟩)
  have hk' : (∑ i, (C i).card % 2) ≤ Fintype.card ι := calc
    _ ≤ ∑ _i : ι, 1 := Finset.sum_le_sum (fun _ _ => by omega)
    _ = _ := by simp
  let : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hnear (i : ι) : ∃ x ∈ C i, ∃ y ∈ S, G.Adj x y := by
    obtain ⟨j, hji⟩ := exists_ne i
    obtain ⟨x, hx⟩ := hne i
    obtain ⟨y, hy⟩ := hne j
    have hy' : y ∉ C i := fun h => hji (hdis j i y hy h)
    obtain ⟨p⟩ := hc.preconnected x y
    obtain ⟨a, -, ha, hb⟩ := p.exists_boundary_dart (C i : Set V) hx hy'
    exact ⟨_, ha, _, (hsep i _ ha _ a.adj).resolve_right hb, a.adj⟩
  have hspos : 0 < S.card := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨_, _, y, hy, _⟩ := hnear i
    exact Finset.card_pos.mpr ⟨y, hy⟩
  obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t : ℕ, 2 * t + 1 ≤ G.minDegree ∧
      (t = 1 ∨ S.card < G.minDegree) ∧
      G.minDegree ≤ t * (∑ i, (C i).card % 2) + 1 := by
    by_cases h : S.card < G.minDegree
    · refine ⟨(G.minDegree - 1) / 2, by omega, Or.inr h, ?_⟩
      have hmul := Nat.mul_le_mul_left ((G.minDegree - 1) / 2)
        (show 3 ≤ ∑ i, (C i).card % 2 by omega)
      omega
    · refine ⟨1, by omega, Or.inl rfl, ?_⟩
      rw [Nat.one_mul]
      omega
  obtain ⟨D, hD, hcost⟩ := assembleDom hcover S (fun _ hx => Or.inl hx) t
    (fun i => saveBlock ht hd (hnear i) (hsep i) (hni i) t ht1 ht2)
  exact addOne D hD (by omega)
end

/-- A prescribed vertex can always be retained within the same bound. -/
theorem dominateAt {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (ht : G.CliqueFree 3) (u : V) (m : ℕ)
    (hmax : ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ m) :
    ∃ D : Finset V, u ∈ D ∧ dominates G D ∧ D.card + G.minDegree ≤ m + 2 := by
  classical
  by_cases hdef : 2 * m + 2 ≤ Fintype.card V
  · exact deficientAt u hn hc ht m hdef hmax
  obtain ⟨v, e⟩ := noIsolates hn hc u
  by_cases hsmall : G.minDegree ≤ 1
  · have hh (x : V) (_ : x ∈ (Finset.univ : Finset V)) : ∃ y ∈ Finset.univ, G.Adj x y := by
      obtain ⟨y, hy⟩ := noIsolates hn hc x
      exact ⟨y, Finset.mem_univ y, hy⟩
    obtain ⟨A, -, hA, hs⟩ := half _ hh
    rw [Finset.card_univ] at hs
    exact ⟨insert u A, Finset.mem_insert_self ..,
      fun x => liftDom (Finset.subset_insert ..) (hA x (Finset.mem_univ x)),
      by have := Finset.card_insert_le u A; omega⟩
  by_cases hd : G.minDegree = 2
  · have hnot (x : V) : ¬ G.neighborFinset x ⊆ ∅ := by
      intro h
      have := (degreeLower x).trans (Finset.card_le_card h)
      rw [Finset.card_empty] at this
      omega
    obtain ⟨Z, hz, -, go⟩ := reserveOne (Finset.mem_univ u) (le_of_eq hd.symm)
      (fun _ _ y _ => Or.inr (Finset.mem_univ y)) (hnot u)
    obtain ⟨A, hu, hA, hs⟩ := go ∅ hz (fun x h => (hnot x h).elim)
    rw [Finset.empty_union] at hA
    rw [Finset.card_univ] at hs
    exact ⟨A, hu, fun x => hA x (Finset.mem_univ x), by omega⟩
  obtain ⟨D, hu, hD, hsize⟩ := highDegreeEdge ht (by omega) e (fun _ _ _ f => f.solve)
  exact ⟨D, hu, hD, by omega⟩

theorem prescribed_vertex {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (ht : G.CliqueFree 3) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      ∀ u : V, ∃ A : Finset V, u ∉ A ∧
        (∀ x : V, x ≠ u → ¬ G.Adj u x → x ∈ A ∨ ∃ y ∈ A, G.Adj x y) ∧
        A.card + G.minDegree ≤ M.edgeSet.ncard + 1 := by
  classical
  obtain ⟨_, M, -, -, hM, hmax⟩ := extrema G
  refine ⟨M, hM, hmax, ?_⟩
  intro u
  obtain ⟨D, hu, hD, hs⟩ := dominateAt G hn hc ht u _ hmax
  refine ⟨D.erase u, Finset.notMem_erase _ _, ?_, ?_⟩
  · intro x hxu hux
    rcases hD x with hx | ⟨y, hy, e⟩
    · exact Or.inl (Finset.mem_erase.mpr ⟨hxu, hx⟩)
    · exact Or.inr ⟨y, Finset.mem_erase.mpr ⟨fun h => hux (h ▸ e.symm), hy⟩, e⟩
  · have := Finset.card_erase_add_one hu
    omega

theorem domination_matching {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (hc : G.Connected)
    (ht : G.CliqueFree 3) :
    ∃ (D : Finset V) (M : G.Subgraph), dominates G D ∧
      (∀ E : Finset V, dominates G E → D.card ≤ E.card) ∧
      M.IsMatching ∧ (∀ N : G.Subgraph, N.IsMatching → N.edgeSet.ncard ≤ M.edgeSet.ncard) ∧
      D.card + G.minDegree ≤ M.edgeSet.ncard + 2 := by
  obtain ⟨D, M, hD, hmin, hM, hmax⟩ := extrema G
  obtain ⟨u⟩ := hc.nonempty
  obtain ⟨A, -, hA, hs⟩ := dominateAt G hn hc ht u _ hmax
  have := hmin A hA
  exact ⟨D, M, hD, hmin, hM, hmax, by omega⟩

end MO519804
