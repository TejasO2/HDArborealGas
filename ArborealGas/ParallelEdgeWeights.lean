import ArborealGas.LabelledContraction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Summing parallel edge weights

In a labelled forest, each occupied unordered pair has a unique occupied
label. Summing the possible labels on that pair gives its effective
weight. This holds for arbitrary coefficients in a commutative semiring,
so it also applies to complex generating polynomials.
-/

namespace ArborealGas

open Finset Set
open scoped BigOperators

section Fibers

variable {L E R : Type*} [DecidableEq L] [DecidableEq E] [CommSemiring R]

/-- Effective weight of one unordered pair in a finite labelled host. -/
def parallelEdgeWeight (V : Finset L) (p : L → E) (w : L → R) (e : E) : R :=
  ∑ a ∈ V.filter (fun a => p a = e), w a

private noncomputable def injectiveImageWeight
    (V : Finset L) (p : L → E) (w : L → R) (S : Finset E) : R := by
  classical
  exact ∑ A ∈ V.powerset,
    if A.image p = S ∧ (↑A : Set L).InjOn p then ∏ a ∈ A, w a else 0

private theorem imageWeight_insert {V : Finset L} {a : L} (ha : a ∉ V)
    (p : L → E) (w : L → R) (S : Finset E) :
    injectiveImageWeight (insert a V) p w S = injectiveImageWeight V p w S +
      if p a ∈ S then w a * injectiveImageWeight V p w (S.erase (p a)) else 0 := by
  classical
  have hN {A : Finset L} (hA : A ∈ V.powerset) : a ∉ A :=
    fun hh => ha (Finset.mem_powerset.mp hA hh)
  have hd : Disjoint V.powerset (V.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro B hB hI
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hI
    exact hN hB (Finset.mem_insert_self a A)
  have hinj : (↑V.powerset : Set (Finset L)).InjOn (insert a) := by
    intro A hA B hB he
    simpa only [Finset.erase_insert (hN hA), Finset.erase_insert (hN hB)] using
      congrArg (fun C : Finset L => C.erase a) he
  have hterm {A : Finset L} (hA : A ∈ V.powerset) :
      (insert a A).image p = S ∧ (↑(insert a A) : Set L).InjOn p ↔
        p a ∈ S ∧ (A.image p = S.erase (p a) ∧ (↑A : Set L).InjOn p) := by
    rw [Finset.coe_insert, Set.injOn_insert (show a ∉ (↑A : Set L) from hN hA),
      ← Finset.coe_image, Finset.image_insert]
    constructor
    · rintro ⟨he, hi, hne⟩
      exact ⟨he ▸ Finset.mem_insert_self _ _, by rw [← he, Finset.erase_insert hne], hi⟩
    · rintro ⟨he, hi, hj⟩
      exact ⟨by rw [hi, Finset.insert_erase he], hj,
        by rw [hi]; exact Finset.not_mem_erase _ _⟩
  unfold injectiveImageWeight
  rw [Finset.powerset_insert, Finset.sum_union hd, Finset.sum_image hinj]
  apply congrArg (fun x => (∑ A ∈ V.powerset,
    if A.image p = S ∧ (↑A : Set L).InjOn p then ∏ a ∈ A, w a else 0) + x)
  by_cases hS : p a ∈ S
  · rw [if_pos hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    simp only [hterm hA, hS, true_and, Finset.prod_insert (hN hA), mul_ite, mul_zero]
  · rw [if_neg hS]
    apply Finset.sum_eq_zero
    intro A hA
    simp only [hterm hA, hS, false_and, if_false]

private theorem parallelEdgeWeight_insert {V : Finset L} {a : L} (ha : a ∉ V)
    (p : L → E) (w : L → R) (e : E) :
    parallelEdgeWeight (insert a V) p w e =
      if p a = e then w a + parallelEdgeWeight V p w e else parallelEdgeWeight V p w e := by
  unfold parallelEdgeWeight
  rw [Finset.filter_insert]
  by_cases he : p a = e
  · simp only [he, if_true]
    exact Finset.sum_insert (fun hm => ha (Finset.mem_filter.mp hm).1)
  · simp only [he, if_false]

/-- A choice of one label for each edge of a prescribed simple edge set
has total weight equal to the product of the effective edge weights. -/
private theorem injectiveImageWeight_eq_prod
    (V : Finset L) (p : L → E) (w : L → R) (S : Finset E) :
    injectiveImageWeight V p w S = ∏ e ∈ S, parallelEdgeWeight V p w e := by
  classical
  induction V using Finset.induction_on generalizing S with
  | empty =>
    by_cases hS : S = ∅
    · subst S
      simp [injectiveImageWeight, parallelEdgeWeight]
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      rw [Finset.prod_eq_zero he (by simp [parallelEdgeWeight])]
      simp [injectiveImageWeight, Ne.symm hS]
  | @insert a V ha ih =>
    rw [imageWeight_insert ha, ih S, ih (S.erase (p a))]
    by_cases hS : p a ∈ S
    · rw [if_pos hS, ← Finset.mul_prod_erase _ _ hS,
        ← Finset.mul_prod_erase S (parallelEdgeWeight (insert a V) p w) hS,
        parallelEdgeWeight_insert ha, if_pos rfl, add_mul, add_comm (w a * _)]
      have heq : ∏ e ∈ S.erase (p a), parallelEdgeWeight (insert a V) p w e =
          ∏ e ∈ S.erase (p a), parallelEdgeWeight V p w e := by
        refine Finset.prod_congr rfl fun e he => ?_
        rw [parallelEdgeWeight_insert ha, if_neg (Finset.mem_erase.mp he).1.symm]
      rw [heq]
    · rw [if_neg hS, add_zero]
      refine Finset.prod_congr rfl fun e he => ?_
      rw [parallelEdgeWeight_insert ha, if_neg (fun (heq : p a = e) => hS (heq.symm ▸ he))]

/-- Group a weighted sum over injective selections by the image of the
selection. The observable may be any function of the occupied images. -/
theorem sum_injective_label_weights {X : Type*} [DecidableEq X]
    (V : Finset L) (p : L → X) (w : L → R) (f : Finset X → R) :
    (∑ A ∈ V.powerset, if (↑A : Set L).InjOn p then (∏ a ∈ A, w a) * f (A.image p) else 0) =
      ∑ S ∈ (V.image p).powerset, (∏ e ∈ S, parallelEdgeWeight V p w e) * f S := by
  classical
  let g (A : Finset L) := if (↑A : Set L).InjOn p then (∏ a ∈ A, w a) * f (A.image p) else 0
  have hmap (A : Finset L) (hA : A ∈ V.powerset) : A.image p ∈ (V.image p).powerset :=
    Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hA))
  change (∑ A ∈ V.powerset, g A) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmap g]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← injectiveImageWeight_eq_prod, injectiveImageWeight, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases he : A.image p = S
  · by_cases hi : (↑A : Set L).InjOn p <;> simp [g, he, hi]
  · simp [he]

end Fibers

section Forests

variable {L V R : Type*} [DecidableEq L] [DecidableEq (Sym2 V)] [CommSemiring R]

/-- The available simple edges are the distinct nonloop unordered pairs. -/
noncomputable def simpleEdgeCandidates (V₀ : Finset L) (p : L → Sym2 V) : Finset (Sym2 V) := by
  classical
  exact (V₀.image p).filter (fun e => ¬e.IsDiag)

/-- The admissible labelled forests have the law of a simple forest with
effective weight equal to the sum of the parallel-label weights. The sum
includes an arbitrary observable of the occupied simple edge set. -/
theorem sum_labelledForest_eq_sum_simpleForest (V₀ : Finset L) (p : L → Sym2 V)
    (w : L → R) (f : Finset (Sym2 V) → R) :
    (∑ A ∈ V₀.powerset, by classical
      exact if labelledForest p (↑A : Set L) then (∏ a ∈ A, w a) * f (A.image p) else 0) =
      ∑ S ∈ (simpleEdgeCandidates V₀ p).powerset, by classical
        exact if (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic then
          (∏ e ∈ S, parallelEdgeWeight V₀ p w e) * f S else 0 := by
  classical
  let good (S : Finset (Sym2 V)) := (∀ e ∈ S, ¬e.IsDiag) ∧
    (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic
  let g S := if good S then f S else 0
  have hf (A : Finset L) : labelledForest p (↑A : Set L) ↔
      (↑A : Set L).InjOn p ∧ good (A.image p) := by
    unfold labelledForest labelledGraph good
    rw [Finset.coe_image]
    have he : (∀ e ∈ A.image p, ¬(e : Sym2 V).IsDiag) ↔
        ∀ a ∈ (↑A : Set L), ¬(p a).IsDiag := by
      simp only [Finset.mem_image, Finset.mem_coe]
      exact ⟨fun h a ha => h (p a) ⟨a, ha, rfl⟩,
        fun h _ ⟨a, ha, he⟩ => he ▸ h a ha⟩
    rw [he]
    exact ⟨fun ⟨hD,hI,hF⟩ => ⟨hI,hD,hF⟩, fun ⟨hI,hD,hF⟩ => ⟨hD,hI,hF⟩⟩
  have hleft :
      (∑ A ∈ V₀.powerset, if labelledForest p (↑A : Set L) then
        (∏ a ∈ A, w a) * f (A.image p) else 0) =
      ∑ A ∈ V₀.powerset, if (↑A : Set L).InjOn p then
        (∏ a ∈ A, w a) * g (A.image p) else 0 := by
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases hi : (↑A : Set L).InjOn p <;> by_cases hg : good (A.image p) <;>
      simp [hf A, hi, hg, g]
  rw [hleft, sum_injective_label_weights]
  unfold simpleEdgeCandidates
  have he :
      ((V₀.image p).powerset.filter fun S => ∀ e ∈ S, ¬e.IsDiag) =
        ((V₀.image p).filter (fun e => ¬e.IsDiag)).powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hS,hdiag⟩ e he => Finset.mem_filter.mpr ⟨hS he,hdiag e he⟩,
      fun hS => ⟨fun _ he => (Finset.mem_filter.mp (hS he)).1,
        fun e he => (Finset.mem_filter.mp (hS he)).2⟩⟩
  rw [← he, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hd : ∀ e ∈ S, ¬e.IsDiag <;>
    by_cases ha : (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic <;>
    simp [g, good, hd, ha]

end Forests

section GraphConfigurations

variable {L V R : Type*} [DecidableEq L] [Fintype V] [DecidableEq V] [CommSemiring R]

noncomputable local instance (G : SimpleGraph V) : DecidableRel G.Adj := Classical.decRel _

omit [Fintype V] in
private theorem edgeFinset_from_nonloop_set (A : Finset (Sym2 V))
    (hn : ∀ e ∈ A, ¬e.IsDiag) :
    (SimpleGraph.fromEdgeSet (↑A : Set (Sym2 V))).edgeFinset = A := by
  classical
  ext e
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
  exact ⟨fun he => he.1, fun he => ⟨he, hn e he⟩⟩

omit [DecidableEq L] in
theorem edgeFinset_labelledGraph_eq_simpleEdgeCandidates
    (V₀ : Finset L) (p : L → Sym2 V) :
    (labelledGraph p (↑V₀ : Set L)).edgeFinset = simpleEdgeCandidates V₀ p := by
  classical
  ext e
  simp only [SimpleGraph.mem_edgeFinset, labelledGraph, SimpleGraph.edgeSet_fromEdgeSet,
    ← Finset.coe_image, simpleEdgeCandidates, Finset.mem_filter, Set.mem_diff,
    Set.mem_setOf_eq, Finset.mem_coe]

private theorem sum_simpleEdgeFinset_eq_sum_graphs (H : SimpleGraph V)
    (w : Sym2 V → R) (f : SimpleGraph V → R) :
    (∑ S ∈ H.edgeFinset.powerset, by
      classical
      exact if (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic then
        (∏ e ∈ S, w e) * f (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))) else 0) =
    ∑ G : SimpleGraph V, by
      classical
      exact if G ≤ H ∧ G.IsAcyclic then (∏ e ∈ G.edgeFinset, w e) * f G else 0 := by
  classical
  let g (G : SimpleGraph V) := if G.IsAcyclic then (∏ e ∈ G.edgeFinset, w e) * f G else 0
  have h (S : Finset (Sym2 V)) (hS : S ∈ H.edgeFinset.powerset) :
      (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).edgeFinset = S :=
    edgeFinset_from_nonloop_set S (fun _ he =>
      SimpleGraph.not_isDiag_of_mem_edgeFinset (Finset.mem_powerset.mp hS he))
  have heq : (∑ G ∈ Finset.univ.filter (fun G : SimpleGraph V => G ≤ H), g G) =
      ∑ G : SimpleGraph V, if G ≤ H ∧ G.IsAcyclic then
        (∏ e ∈ G.edgeFinset, w e) * f G else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hG : G ≤ H <;> simp [g, hG]
  rw [← heq]
  refine Finset.sum_bij (fun (S : Finset (Sym2 V)) _ => SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))) ?_ ?_ ?_ ?_
  · intro S hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.edgeFinset_subset_edgeFinset.mp ?_⟩
    rw [h S hS]
    exact Finset.mem_powerset.mp hS
  · intro A hA B hB he
    exact (h A hA).symm.trans ((SimpleGraph.edgeFinset_inj.mpr he).trans (h B hB))
  · intro G hG
    refine ⟨G.edgeFinset, Finset.mem_powerset.mpr
      (SimpleGraph.edgeFinset_mono (Finset.mem_filter.mp hG).2), ?_⟩
    change SimpleGraph.fromEdgeSet (↑G.edgeFinset : Set (Sym2 V)) = G
    rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
  · intro S hS
    dsimp only [g]
    by_cases ha : (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))).IsAcyclic
    · simp only [ha, if_true]
      apply congrArg (fun x => x * f (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V))))
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext e
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet,
        Set.mem_diff, Set.mem_setOf_eq, Finset.mem_coe]
      exact ⟨fun he => ⟨he, SimpleGraph.not_isDiag_of_mem_edgeFinset
        (Finset.mem_powerset.mp hS he)⟩, And.left⟩
    · simp only [ha, if_false]

/-- The exact weighted simple-graph law corresponding to a labelled forest.
In the simple graph weights, each parallel class is represented by the
sum of the original weights. -/
theorem sum_labelledForest_eq_sum_simpleGraphs (V₀ : Finset L) (p : L → Sym2 V)
    (w : L → R) (f : SimpleGraph V → R) :
    (∑ A ∈ V₀.powerset, by
      classical
      exact if labelledForest p (↑A : Set L) then (∏ a ∈ A, w a) * f (labelledGraph p ↑A) else 0) =
    ∑ G : SimpleGraph V, by
      classical
      exact if G ≤ labelledGraph p (↑V₀ : Set L) ∧ G.IsAcyclic then
        (∏ e ∈ G.edgeFinset, parallelEdgeWeight V₀ p w e) * f G else 0 := by
  classical
  trans ∑ A ∈ V₀.powerset, if labelledForest p (↑A : Set L) then
      (∏ a ∈ A, w a) * f (SimpleGraph.fromEdgeSet (↑(A.image p) : Set (Sym2 V))) else 0
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.coe_image, ← labelledGraph]
  · rw [sum_labelledForest_eq_sum_simpleForest V₀ p w
      (fun S => f (SimpleGraph.fromEdgeSet (↑S : Set (Sym2 V)))),
      ← edgeFinset_labelledGraph_eq_simpleEdgeCandidates]
    exact sum_simpleEdgeFinset_eq_sum_graphs _ _ _

end GraphConfigurations

end ArborealGas
