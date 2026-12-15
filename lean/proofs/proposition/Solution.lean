-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.SongClassification

open D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer
open D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Product
open SongQuestion4 Matrix
open scoped Matrix.Norms.Operator

private theorem songCayleyInput_iff (Λ : Set SongCayleyTimeCircle) :
    songCayleyInput Λ ↔ Question4Input Λ := by
  unfold songCayleyInput Question4Input
  first
  | rfl
  | aesop (config := { terminal := true })
  | have hcos (x y : ℝ) :
        (∃ q : ℚ, Real.cos (2 * Real.pi * (x - y)) = (q : ℝ)) ↔
          ∃ q : ℚ, (q : ℝ) = Real.cos (2 * Real.pi * (x - y)) := by
      exact exists_congr fun _ => eq_comm
    simp only [hcos] <;> aesop (config := { terminal := true })

private theorem songCayleyGrid_eq (h : ℕ) :
    songCayleyGrid h = (grid h : Set TimeCircle) := by
  apply Set.ext
  intro r
  -- The same index is a bounded natural on the left and a `Fin h` on the right.
  simp only [songCayleyGrid, grid, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image,
    Finset.mem_map, Finset.mem_range, Finset.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨j, hj, hresidue⟩
    apply Exists.intro (⟨j, hj⟩ : Fin h)
    first
    | simpa [div_eq_mul_inv, mul_comm, eq_comm] using hresidue
    | push_cast at hresidue ⊢
      simpa [div_eq_mul_inv, mul_comm, eq_comm] using hresidue
    | simp only [← AddCircle.coe_nsmul, nsmul_eq_mul] at hresidue ⊢
      simpa [div_eq_mul_inv, mul_comm, eq_comm] using hresidue
  · rintro ⟨j, hresidue⟩
    apply Exists.intro j.val
    apply And.intro j.isLt
    first
    | simpa [div_eq_mul_inv, mul_comm, eq_comm] using hresidue
    | push_cast at hresidue ⊢
      simpa [div_eq_mul_inv, mul_comm, eq_comm] using hresidue
    | simp only [← AddCircle.coe_nsmul, nsmul_eq_mul] at hresidue ⊢
      simpa [div_eq_mul_inv, mul_comm, eq_comm] using hresidue

private theorem songCayleySkewAdj_eq {G : Type} [Group G] [DecidableEq G] (S : Set G) :
    songCayleySkewAdj S = skewAdj S := by
  classical
  ext x y
  first
  | rfl
  | by_cases hxy : x⁻¹ * y ∈ S <;> by_cases hyx : y⁻¹ * x ∈ S <;>
      simp [songCayleySkewAdj, skewAdj, hxy, hyx]

private theorem songCayleyRealizable_iff (Λ : Set SongCayleyTimeCircle) :
    songCayleyRealizable Λ ↔ CayleyRealizable.{0} Λ := by
  unfold songCayleyRealizable CayleyRealizable
  refine exists_congr fun G => exists_congr fun group => exists_congr fun finite =>
    exists_congr fun decEq => ?_
  letI : Group G := group
  letI : Fintype G := finite
  letI : DecidableEq G := decEq
  refine exists_congr fun S => exists_congr fun a => exists_congr fun T => ?_
  have hA := songCayleySkewAdj_eq S
  have htransfer (t : ℝ) (x y : G) : songCayleyTransfer S t x y ↔ SongTransfers S t x y := by
    rw [songTransfers_iff_walk_eq, songCayleyTransfer, hA] <;> rfl
  have hH : songCayleyHermitian S = hermitianAdj S := by
    ext x y
    simp [songCayleyHermitian, hermitianAdj, hA, mul_comm]
  have hsupp : songCayleySupport S a = eigenvalueSupport S a := by
    simp only [songCayleySupport, eigenvalueSupport, hH]
  have hconn (hS : Oriented S) : songCayleyUnderlying S hS = underlyingGraph S hS := by
    ext x y
    first
    | rfl
    | exact or_comm
    | by_cases hxy : x = y
      · subst y
        simp
      · simp [songCayleyUnderlying, underlyingGraph, hxy, Ne.symm hxy, or_comm]
  change _ ↔
    (∃ hS : Oriented S, (underlyingGraph S hS).Connected) ∧
    (∃ θ ∈ eigenvalueSupport S a, ∃ η ∈ eigenvalueSupport S a, θ ≠ η) ∧
    IsLeast {t : ℝ | 0 < t ∧ SongTransfers S t a a} T ∧
    Λ = {r | ∃ t : ℝ, (∃ b, SongTransfers S t a b) ∧ ((t / T : ℝ) : TimeCircle) = r}
  simp only [hsupp, htransfer, hconn]

theorem wishpool_solution : wishpool_target_prop := by
  intro Λ
  simpa only [← songCayleyInput_iff, ← songCayleyRealizable_iff, ← songCayleyGrid_eq] using
    (SongQuestion4.question4_cayley_classification.{0} Λ)
