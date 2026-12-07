import ArborealGas.BoundaryMarkLaw
import ArborealGas.FiniteLabelledQuotient
import ArborealGas.ParallelEdgeWeights

/-! # Generating polynomials for the labelled marked box law -/

namespace ArborealGas

open scoped BigOperators Sym2

/-- The generating variable attached to an original mark label. -/
def boxLabelArgument {d m : ℕ} (z : BoxSite d m → ℂ) : BoxGhostLabel d → ℂ
  | Sum.inl _ => 1
  | Sum.inr a => if ha : a ∈ boxSites d m then z ⟨a,ha⟩ else 1

theorem prod_boxLabelArgument {d m : ℕ} (z : BoxSite d m → ℂ) (A : Finset (BoxGhostLabel d)) :
    ∏ e ∈ A, boxLabelArgument z e = ∏ a ∈ boxMarkObservation A, z a := by
  classical
  let mark (a : BoxSite d m) : BoxGhostLabel d := Sum.inr a.val
  let isMark (e : BoxGhostLabel d) : Prop := match e with
    | Sum.inl _ => False
    | Sum.inr a => a ∈ boxSites d m
  have hset : (boxMarkObservation A).image mark = A.filter isMark := by
    ext e
    cases e with
    | inl e => simp [mark, isMark]
    | inr a =>
      simp only [Finset.mem_image, Finset.mem_filter, mem_boxMarkObservation, mark, Sum.inr.injEq, isMark]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨hx,x.property⟩
      · rintro ⟨ha,hx⟩
        exact ⟨⟨a,hx⟩,ha,rfl⟩
  have hprod : (∏ e ∈ A.filter isMark, boxLabelArgument z e) =
      ∏ a ∈ boxMarkObservation A, z a := by
    rw [← hset, Finset.prod_image]
    · exact Finset.prod_congr rfl fun a _ => by simp [mark, boxLabelArgument, a.property]
    · exact fun a _ b _ h => Subtype.ext (Sum.inr.inj h)
  rw [← hprod, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  cases e with
  | inl e => simp [boxLabelArgument, isMark]
  | inr a => by_cases h : a ∈ boxSites d m <;> simp [boxLabelArgument, isMark, h]

theorem generatingPolynomial_weightedObservationMass {A V : Type*} [Fintype V] [DecidableEq V]
    (samples : Finset A) (w : A → ℝ) (observe : A → Finset V) (z : V → ℂ) :
    markGeneratingPolynomial (weightedObservationMass samples w observe) z =
      (∑ a ∈ samples, (w a : ℂ) * ∏ i ∈ observe a, z i) / (↑(∑ a ∈ samples, w a) : ℂ) := by
  classical
  let den : ℂ := ((∑ a ∈ samples, w a) : ℝ)
  let product (U : Finset V) := ∏ i ∈ U, z i
  unfold markGeneratingPolynomial
  change (∑ U, (weightedObservationMass samples w observe U : ℂ) * product U) = _ / den
  rw [Finset.sum_div]
  calc
    _ = ∑ U, ∑ a ∈ samples, (if observe a = U then (w a : ℂ) * product U else 0) / den := by
      apply Finset.sum_congr rfl
      intro U _
      unfold weightedObservationMass
      rw [Complex.ofReal_div, div_mul_eq_mul_div, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : observe a = U <;> simp [h,den]
    _ = ∑ a ∈ samples, ∑ U, (if observe a = U then (w a : ℂ) * product U else 0) / den :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_div]
      congr 1
      have he (U : Finset V) :
          (if observe a = U then (w a : ℂ) * product U else 0) =
            if observe a = U then (w a : ℂ) * product (observe a) else 0 := by
        by_cases h : observe a = U <;> simp [h]
      simp [he, eq_comm, product]

open Classical in
/-- Expanding the observed mark law replaces every mark-edge weight by the
same weight times its generating variable. -/
theorem boxGhostMarkMass_generating {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (z : BoxSite d m → ℂ) :
    let good := fun A : Finset (BoxGhostLabel d) => labelledForest (boxGhostEndpoint cls) (↑A : Set _)
    let C := boxGhostCandidates bulk m
    markGeneratingPolynomial (boxGhostMarkMass m cls bulk w) z =
      (∑ A ∈ C.powerset, if good A then ∏ e ∈ A, (w e : ℂ) * boxLabelArgument z e else 0) /
        (hereditaryPartition good w C : ℂ) := by
  dsimp only
  unfold boxGhostMarkMass
  rw [generatingPolynomial_weightedObservationMass]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  unfold labelledProductWeight
  by_cases hA : labelledForest (boxGhostEndpoint cls) (↑A : Set (BoxGhostLabel d))
  · simp [hA, Complex.ofReal_prod, Finset.prod_mul_distrib, prod_boxLabelArgument]
  · simp [hA]

open Classical in
/-- The expansion with all parallel labels combined into one effective edge weight. -/
theorem boxGhostMarkMass_generating_combined {d m : ℕ} {W : Type*} (cls : Lattice d → W)
    (bulk : Finset (Sym2 (Lattice d))) (w : BoxGhostLabel d → ℝ) (z : BoxSite d m → ℂ) :
    let good := fun A : Finset (BoxGhostLabel d) => labelledForest (boxGhostEndpoint cls) (↑A : Set _)
    let C := boxGhostCandidates bulk m
    let p := boxGhostEndpoint cls
    let weight := fun e : BoxGhostLabel d => (w e : ℂ) * boxLabelArgument z e
    markGeneratingPolynomial (boxGhostMarkMass m cls bulk w) z =
      (∑ B ∈ (simpleEdgeCandidates C p).powerset,
        if (SimpleGraph.fromEdgeSet (↑B : Set (Sym2 (Option W)))).IsAcyclic then
          ∏ e ∈ B, parallelEdgeWeight C p weight e else 0) /
        (hereditaryPartition good w C : ℂ) := by
  dsimp only
  rw [boxGhostMarkMass_generating]
  congr 1
  simpa only [mul_one] using sum_labelledForest_eq_sum_simpleForest
    (boxGhostCandidates bulk m) (boxGhostEndpoint cls)
    (fun e => (w e : ℂ) * boxLabelArgument z e) (fun _ => 1)

open Classical in
/-- The finite quotient's simple graph expansion with the effective complex weights. -/
theorem boxGhostMarkMass_generating_finite {d m : ℕ} {W : Type*} [DecidableEq W]
    (cls : Lattice d → W) (bulk : Finset (Sym2 (Lattice d)))
    (hbulk : ∀ e ∈ bulk, ∀ a ∈ e, a ∈ boxSites d m)
    (w : BoxGhostLabel d → ℝ) (z : BoxSite d m → ℂ) :
    let good := fun A : Finset (BoxGhostLabel d) => labelledForest (boxGhostEndpoint cls) (↑A : Set _)
    let C := boxGhostCandidates bulk m
    let p := finiteBoxGhostEndpoint m cls
    let weight := fun e : BoxGhostLabel d => (w e : ℂ) * boxLabelArgument z e
    markGeneratingPolynomial (boxGhostMarkMass m cls bulk w) z =
      (∑ G : SimpleGraph (Option (↥(boxQuotientClasses m cls))),
        if G ≤ labelledGraph p (↑C : Set _) ∧ G.IsAcyclic then
          ∏ e ∈ G.edgeFinset, parallelEdgeWeight C p weight e else 0) /
        (hereditaryPartition good w C : ℂ) := by
  dsimp only
  rw [boxGhostMarkMass_generating]
  apply congrArg (fun x : ℂ => x / (hereditaryPartition
    (fun A => labelledForest (boxGhostEndpoint cls) (↑A : Set (BoxGhostLabel d))) w
    (boxGhostCandidates bulk m) : ℂ))
  let C := boxGhostCandidates bulk m
  let p := finiteBoxGhostEndpoint m cls
  let weight := fun e : BoxGhostLabel d => (w e : ℂ) * boxLabelArgument z e
  calc
    _ = ∑ A ∈ C.powerset, if labelledForest p (↑A : Set _) then ∏ e ∈ A, weight e else 0 := by
      apply Finset.sum_congr rfl
      intro A hA
      have h := finiteBoxGhostEndpoint_labelledForest_iff (cls := cls) hbulk (Finset.mem_powerset.mp hA)
      change labelledForest p (↑A : Set _) ↔ labelledForest (boxGhostEndpoint cls) (↑A : Set _) at h
      simp only [h, weight]
    _ = _ := by simpa only [mul_one] using sum_labelledForest_eq_sum_simpleGraphs C p weight (fun _ => 1)

end ArborealGas
