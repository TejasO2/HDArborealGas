import ArborealGas.Torus
import ArborealGas.LatticePath

/-! Projection of prescribed lattice paths to sufficiently large tori. -/

namespace ArborealGas

open SimpleGraph
open scoped BigOperators

private theorem side_gt_index (scale : TorusScale) (n : ℕ) : n < scale.side n := by
  unfold TorusScale.side
  exact ((Nat.lt_succ_self n).trans ((n + 1).lt_two_pow_self)).trans_le
    (Nat.pow_le_pow_left (by have := scale.three_le; omega : 2 ≤ scale.L) _)

theorem torusSite_injOn_eventually {d : ℕ} (scale : TorusScale) (S : Finset (Lattice d)) :
    ∃ N : ℕ, ∀ n ≥ N, Set.InjOn (torusSite scale n) (↑S : Set (Lattice d)) := by
  let radius := ∑ x ∈ S, ∑ i : Fin d, (x i).natAbs
  refine ⟨2 * radius, fun n hn x hx y hy heq => ?_⟩
  ext i
  have hcast : (x i : ZMod (scale.side n)) = (y i : ZMod (scale.side n)) := congrFun heq i
  have hdvd : (scale.side n : ℤ) ∣ y i - x i := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcast
  have bound (z : Lattice d) (hz : z ∈ S) : (z i).natAbs ≤ radius := by
    calc
      (z i).natAbs ≤ ∑ j : Fin d, (z j).natAbs :=
        Finset.single_le_sum (f := fun j => (z j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ radius :=
        Finset.single_le_sum (f := fun a => ∑ j : Fin d, (a j).natAbs) (fun _ _ => Nat.zero_le _) hz
  have hside : (y i - x i).natAbs < scale.side n := by
    have habs : (y i - x i).natAbs ≤ (y i).natAbs + (x i).natAbs := by
      simpa only [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le (y i) (-(x i))
    have hx' := bound x hx
    have hy' := bound y hy
    have hs := side_gt_index scale n
    omega
  have hzero : y i - x i = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by simpa using hside)
  omega

/-- Nearest-neighbour steps project to nearest-neighbour torus steps. -/
def torusSiteHom (scale : TorusScale) (d n : ℕ) : latticeGraph d →g torusGraph scale d n where
  toFun := torusSite scale n
  map_rel' := by
    intro a b hab
    obtain ⟨i, hi, hsame⟩ := hab
    have hi' : a i - b i = 1 ∨ b i - a i = 1 := by omega
    have hstep : ((a i : ℤ) : ZMod (scale.side n)) - (b i : ℤ) = 1 ∨
        ((b i : ℤ) : ZMod (scale.side n)) - (a i : ℤ) = 1 := by
      rcases hi' with h | h
      · left
        rw [← Int.cast_sub, h, Int.cast_one]
      · right
        rw [← Int.cast_sub, h, Int.cast_one]
    have hs : 1 < scale.side n := by
      unfold TorusScale.side
      exact Nat.one_lt_pow (by omega : n + 1 ≠ 0) (by have := scale.three_le; omega)
    letI : Fact (1 < scale.side n) := ⟨hs⟩
    have h01 : (0 : ZMod (scale.side n)) ≠ 1 := zero_ne_one
    refine ⟨?_, i, hstep, fun j hj => congrArg (fun z : ℤ => (z : ZMod (scale.side n))) (hsame j hj)⟩
    intro eq
    have he := congrFun eq i
    change (a i : ZMod (scale.side n)) = (b i : ZMod (scale.side n)) at he
    simp [he, h01] at hstep

theorem walk_support_injective {V : Type*} {G : SimpleGraph V} {a b : V}
    (p q : G.Walk a b) (h : p.support = q.support) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at h
  | cons e p ih =>
    cases q with
    | nil => simp at h
    | @cons _ c _ f q =>
      have htail := (List.cons.inj h).2
      have head_of_walk {x y : V} (r : G.Walk x y) : r.support.head? = some x := by
        cases r <;> rfl
      have hc := congrArg List.head? htail
      rw [head_of_walk, head_of_walk, Option.some.injEq] at hc
      subst c
      cases ih q htail
      rfl

/-- Projection preserves simplicity whenever it is injective on the path. -/
theorem torusPath_isPath {d : ℕ} {a b : Lattice d}
    (scale : TorusScale) (n : ℕ) (γ : LatticePath d a b)
    (hinj : Set.InjOn (torusSite scale n) (↑(pathSites γ) : Set (Lattice d))) :
    (γ.1.map (torusSiteHom scale d n)).IsPath := by
  rw [Walk.isPath_def, Walk.support_map]
  exact List.Nodup.map_on (fun x hx y hy h =>
    hinj (by simpa [pathSites] using hx) (by simpa [pathSites] using hy) h) γ.2.support_nodup

private theorem list_eq_of_map_eq_on {V W : Type*} (f : V → W) (l r : List V)
    (hinj : ∀ x ∈ l, ∀ y ∈ r, f x = f y → x = y) (h : l.map f = r.map f) : l = r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons x l ih =>
    cases r with
    | nil => simp at h
    | cons y r =>
      obtain ⟨he, ht⟩ := List.cons.inj h
      have hxy := hinj x (List.mem_cons_self ..) y (List.mem_cons_self ..) he
      have hlr := ih r (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb)) ht
      simp [hxy, hlr]

/-- Two paths whose union of vertices projects injectively remain distinct. -/
theorem torusPath_eq_of_map_eq {d : ℕ} {a b : Lattice d}
    (scale : TorusScale) (n : ℕ) (γ η : LatticePath d a b)
    (hinj : Set.InjOn (torusSite scale n) (↑(pathSites γ ∪ pathSites η) : Set (Lattice d)))
    (heq : γ.1.map (torusSiteHom scale d n) = η.1.map (torusSiteHom scale d n)) :
    γ = η := by
  apply Subtype.ext
  apply walk_support_injective
  have hm := congrArg Walk.support heq
  rw [Walk.support_map, Walk.support_map] at hm
  apply list_eq_of_map_eq_on (torusSite scale n) _ _ _ hm
  intro x hx y hy h
  exact hinj
    (Finset.mem_union_left _ (by simpa [pathSites] using hx))
    (Finset.mem_union_right _ (by simpa [pathSites] using hy)) h

end ArborealGas
