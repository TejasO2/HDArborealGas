import ArborealGas.CutProof
import Mathlib.Order.KonigLemma

/-!
# The edge-deletion consequence of one-endedness

Halberstam and Hutchcroft define a one-ended tree by uniqueness of its infinite
simple path from every vertex. Two infinite sides of an edge in a locally finite
forest would give two such paths, one in the first side and the other obtained
by crossing the edge and continuing in the second side.
-/

namespace ArborealGas

open Classical MeasureTheory SimpleGraph Set
open scoped Sym2

/-- An infinite simple path of `G` starting at `a`. -/
def IsRayFrom {V : Type*} (G : SimpleGraph V) (a : V) (r : ℕ → V) : Prop :=
  r 0 = a ∧ Function.Injective r ∧ ∀ n, G.Adj (r n) (r (n + 1))

/-- Every vertex in an infinite component has a unique infinite simple path
starting there, as in Halberstam and Hutchcroft's Theorem 1.4. -/
def HasOneEndedTrees {d : ℕ} (ω : Configuration d) : Prop :=
  ∀ a, (tree ω a).Infinite → ∃! r, IsRayFrom ω a r

section RayExistence

variable {V : Type*} {G : SimpleGraph V} {a : V}

private def neighbourhood (G : SimpleGraph V) (a : V) : ℕ → Set V
  | 0 => {a}
  | n + 1 => neighbourhood G a n ∪ ⋃ x : neighbourhood G a n, G.neighborSet x.1

private theorem neighbourhood_finite (hLoc : ∀ x, (G.neighborSet x).Finite) (n : ℕ) :
    (neighbourhood G a n).Finite := by
  induction n with
  | zero => exact Set.finite_singleton _
  | succ n ih =>
    letI : Finite (neighbourhood G a n) := finite_coe_iff.mpr ih
    exact ih.union (Set.finite_iUnion (fun x : neighbourhood G a n => hLoc x.1))

private theorem neighbourhood_mono (G : SimpleGraph V) (a : V) :
    Monotone (neighbourhood G a) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem walk_end_mem_neighbourhood {a b : V} (p : G.Walk a b) :
    b ∈ neighbourhood G a p.length := by
  induction p using Walk.concatRec with
  | Hnil => rfl
  | Hconcat p h ih =>
    rw [Walk.length_concat, neighbourhood]
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨_, ih⟩, h⟩)

private def RayPrefix (G : SimpleGraph V) (a : V) (n : ℕ) :=
  {f : Fin (n + 1) → V // f 0 = a ∧ Function.Injective f ∧
    ∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)}

private def truncatePrefix {i j : ℕ} (h : i ≤ j) (p : RayPrefix G a j) : RayPrefix G a i := by
  refine ⟨fun k => p.1 (k.castLE (Nat.succ_le_succ h)), by simpa using p.2.1, ?_, ?_⟩
  · intro k k' heq
    exact Fin.ext (congrArg (fun t : Fin (j + 1) => t.val) (p.2.2.1 heq))
  · intro k
    exact p.2.2.2 (k.castLE h)

private theorem prefix_fiber_finite (hLoc : ∀ x, (G.neighborSet x).Finite)
    (n : ℕ) (p : RayPrefix G a n) :
    {q : RayPrefix G a (n + 1) | truncatePrefix (Nat.le_add_right n 1) q = p}.Finite := by
  let lastVertex (q : RayPrefix G a (n + 1)) := q.1 (Fin.last (n + 1))
  refine (Set.finite_image_iff (f := lastVertex) ?_).mp ((hLoc (p.1 (Fin.last n))).subset ?_)
  · intro q hq q' hq' hlast
    apply Subtype.ext
    funext i
    refine Fin.lastCases hlast (fun j => ?_) i
    have heq : truncatePrefix (Nat.le_add_right n 1) q =
        truncatePrefix (Nat.le_add_right n 1) q' := hq.trans hq'.symm
    exact congrArg (fun w : RayPrefix G a n => w.1 j) heq
  · rintro _ ⟨q, hq, rfl⟩
    have hPenult : q.1 (Fin.last n).castSucc = p.1 (Fin.last n) :=
      congrArg (fun w : RayPrefix G a n => w.1 (Fin.last n)) hq
    change G.Adj (p.1 (Fin.last n)) (lastVertex q)
    rw [← hPenult]
    exact q.2.2.2 (Fin.last n)

private theorem ray_prefix_nonempty (hLoc : ∀ x, (G.neighborSet x).Finite)
    (hInf : {x | G.Reachable a x}.Infinite) (n : ℕ) : Nonempty (RayPrefix G a n) := by
  have hNot : ¬ {x | G.Reachable a x} ⊆ neighbourhood G a n :=
    fun h => hInf ((neighbourhood_finite hLoc n).subset h)
  obtain ⟨b, hb, hOut⟩ := Set.not_subset.mp hNot
  obtain ⟨w⟩ := hb
  let p := w.toPath
  have hLong : n ≤ p.1.length := by
    by_contra! hShort
    exact hOut (neighbourhood_mono G a hShort.le (walk_end_mem_neighbourhood p.1))
  refine ⟨⟨fun i => p.1.getVert i.val, by simp, ?_, ?_⟩⟩
  · intro i j heq
    apply Fin.ext
    have hi : i.val ≤ p.1.length := (Nat.le_of_lt_succ i.isLt).trans hLong
    have hj : j.val ≤ p.1.length := (Nat.le_of_lt_succ j.isLt).trans hLong
    exact p.2.getVert_injOn hi hj heq
  · intro i
    exact p.1.adj_getVert_succ (i.isLt.trans_le hLong)

/-- An infinite component of a locally finite graph contains an infinite
simple path from any specified vertex. The compatible paths come from the
finite inverse-system form of Kőnig's infinity lemma. -/
theorem ray_of_infinite_reachable (hLoc : ∀ x, (G.neighborSet x).Finite)
    (hInf : {x | G.Reachable a x}.Infinite) : ∃ r, IsRayFrom G a r := by
  letI : ∀ n, Nonempty (RayPrefix G a n) := ray_prefix_nonempty hLoc hInf
  haveI : Subsingleton (RayPrefix G a 0) := ⟨fun p q => Subtype.ext (funext (fun i => by
    have hi : i = 0 := by
      apply Fin.ext
      have := i.isLt
      omega
    simpa [hi] using p.2.1.trans q.2.1.symm))⟩
  obtain ⟨p, hp⟩ := exists_seq_forall_proj_of_forall_finite
    (α := RayPrefix G a) (fun h => truncatePrefix h)
    (fun _ _ => Subtype.ext rfl) (fun _ _ _ _ _ _ => Subtype.ext rfl) (prefix_fiber_finite hLoc)
  let r (n : ℕ) := (p n).1 (Fin.last n)
  have hEval {i j : ℕ} (h : i ≤ j) : (p j).1 ⟨i, Nat.lt_succ_of_le h⟩ = r i :=
    congrArg (fun w : RayPrefix G a i => w.1 (Fin.last i)) (hp h)
  refine ⟨r, (p 0).2.1, ?_, ?_⟩
  · intro i j heq
    let n := max i j
    have hi : i ≤ n := le_max_left _ _
    have hj : j ≤ n := le_max_right _ _
    exact congrArg Fin.val ((p n).2.2.1 ((hEval hi).trans (heq.trans (hEval hj).symm)))
  · intro i
    have h := (p (i + 1)).2.2.2 (Fin.last i)
    rw [← hEval (Nat.le_succ i)]
    exact h

end RayExistence

private theorem ray_reachable {V : Type*} {G : SimpleGraph V} {a : V}
    {r : ℕ → V} (hr : IsRayFrom G a r) (n : ℕ) : G.Reachable a (r n) := by
  induction n with
  | zero => rw [hr.1]
  | succ n ih => exact ih.trans (hr.2.2 n).reachable

private theorem latticeGraph_finite_neighbours {d : ℕ} {G : SimpleGraph (Lattice d)}
    (h : ∀ ⦃a b⦄, G.Adj a b → nearestNeighbour a b) (a : Lattice d) :
    (G.neighborSet a).Finite := by
  apply (Set.finite_range (fun i : Fin d × Bool => a + directedStep i)).subset
  intro b hb
  obtain ⟨i, hi⟩ := (coordinate_neighbour_iff_directedStep a b).mp (h hb)
  exact ⟨i, hi.symm⟩

/-- The one-endedness theorem in its ray formulation implies the cut
condition used by the single-edge resampling identities. -/
theorem HasOneEndedTrees.noTwoInfiniteSides {d : ℕ} {ω : Configuration d}
    (h : HasOneEndedTrees ω) (hω : IsLatticeForest ω) : HasNoTwoInfiniteSides ω := by
  intro u v huv hV
  by_contra hU
  let H := ω.deleteEdges {s(u,v)}
  have hLE : H ≤ (show SimpleGraph (Lattice d) from ω) := ω.deleteEdges_le _
  have hNo := delete_not_reachable hω.1 huv
  have hLoc : ∀ a, (H.neighborSet a).Finite :=
    latticeGraph_finite_neighbours (fun _ _ hxy => hω.2 (hLE hxy))
  have hTree (a x : Lattice d) (G : Configuration d) :
      x ∈ tree G a ↔ G.Reachable a x := by
    change G.connectedComponentMk x = G.connectedComponentMk a ↔ _
    rw [ConnectedComponent.eq, reachable_comm]
  have hInfU : {x | H.Reachable u x}.Infinite :=
    (show (tree H u).Infinite from hU).mono (fun _ hx => (hTree u _ H).mp hx)
  have hInfV : {x | H.Reachable v x}.Infinite := hV.mono (fun _ hx => (hTree v _ H).mp hx)
  obtain ⟨r, hr⟩ := ray_of_infinite_reachable hLoc hInfU
  obtain ⟨s', hs⟩ := ray_of_infinite_reachable hLoc hInfV
  let s : ℕ → Lattice d
    | 0 => u
    | n + 1 => s' n
  have hr' : IsRayFrom ω u r := ⟨hr.1, hr.2.1, fun n => hLE (hr.2.2 n)⟩
  have hsAvoid (n : ℕ) : s' n ≠ u := by
    intro heq
    have hrn : H.Reachable v (s' n) := ray_reachable hs n
    rw [heq] at hrn
    exact hNo hrn.symm
  have hs' : IsRayFrom ω u s := by
    refine ⟨rfl, ?_, ?_⟩
    · intro i j heq
      cases i <;> cases j
      · rfl
      · exact (hsAvoid _ heq.symm).elim
      · exact (hsAvoid _ heq).elim
      · exact congrArg Nat.succ (hs.2.1 heq)
    · intro n
      cases n with
      | zero => simpa [s, hs.1] using huv
      | succ n => exact hLE (hs.2.2 n)
  have hωInf : (tree ω u).Infinite :=
    hInfU.mono (fun _ hx => (hTree u _ ω).mpr (hx.mono hLE))
  obtain ⟨t, _, ht⟩ := h u hωInf
  have heq : r = s := (ht r hr').trans (ht s hs').symm
  have hAtOne : r 1 = v := (congrFun heq 1).trans hs.1
  have hr1 := ray_reachable hr 1
  rw [hAtOne] at hr1
  exact hNo hr1

/-- Apply the geometric implication on the common full-measure set of
forests and one-ended configurations. -/
theorem IsWiredGibbs.ae_noTwoInfiniteSides {d : ℕ} {β : ℝ} {μ : Measure (Configuration d)}
    (hG : IsWiredGibbs β μ) (h : ∀ᵐ ω ∂μ, HasOneEndedTrees ω) :
    ∀ᵐ ω ∂μ, HasNoTwoInfiniteSides ω := by
  filter_upwards [h, hG.2.2.1] with ω hEnd hForest
  exact hEnd.noTwoInfiniteSides hForest

end ArborealGas
