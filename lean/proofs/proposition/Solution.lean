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

private theorem songCayleyGrid_eq (h : ℕ) (hh : 0 < h) :
    songCayleyGrid h = (grid h : Set TimeCircle) := by
  let step : TimeCircle := ((1 / (h : ℝ) : ℝ) : TimeCircle)
  have hmul (z : ℤ) : z • step = (((z : ℝ) / (h : ℝ) : ℝ) : TimeCircle) := by
    dsimp only [step]
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, ← mul_div_assoc, mul_one]
  have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have hperiod : (h : ℤ) • step = 0 := by
    simpa only [Int.cast_natCast, div_self hhR, AddCircle.coe_period] using hmul (h : ℤ)
  apply Set.ext
  intro r
  change (∃ j : ℕ, j < h ∧ (((j : ℝ) / (h : ℝ) : ℝ) : TimeCircle) = r) ↔
    ∃ z : ℤ, z • step = r
  constructor
  · rintro ⟨j, _, hresidue⟩
    refine ⟨(j : ℤ), (hmul (j : ℤ)).trans ?_⟩
    simpa only [Int.cast_natCast] using hresidue
  · rintro ⟨z, hz⟩
    -- The Euclidean remainder gives a representative in the target's index range.
    have hhZ : (0 : ℤ) < (h : ℤ) := by exact_mod_cast hh
    let remainder : ℕ := (z % (h : ℤ)).toNat
    have hremainder : (remainder : ℤ) = z % (h : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hhZ))
    have hlt : remainder < h := by
      have hmod_lt := Int.emod_lt_of_pos z hhZ
      omega
    refine ⟨remainder, hlt, ?_⟩
    calc
      (((remainder : ℝ) / (h : ℝ) : ℝ) : TimeCircle) =
          (z % (h : ℤ)) • step := by
        rw [← hremainder]
        simpa only [Int.cast_natCast] using (hmul (remainder : ℤ)).symm
      _ = (z % (h : ℤ) + (h : ℤ) * (z / (h : ℤ))) • step := by
        rw [add_zsmul, mul_comm (h : ℤ) (z / (h : ℤ)), mul_zsmul, hperiod,
          zsmul_zero, add_zero]
      _ = z • step := by rw [Int.emod_add_mul_ediv]
      _ = r := hz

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
  have hconnected :
      (∃ hS : ∀ s ∈ S, s⁻¹ ∉ S, (songCayleyUnderlying S hS).Connected) ↔
        (∃ hS : Oriented S, (underlyingGraph S hS).Connected) := by
    change (∃ hS : Oriented S, (songCayleyUnderlying S hS).Connected) ↔ _
    refine exists_congr fun hS => ?_
    rw [hconn hS]
  change _ ↔
    (∃ hS : Oriented S, (underlyingGraph S hS).Connected) ∧
    (∃ θ ∈ eigenvalueSupport S a, ∃ η ∈ eigenvalueSupport S a, θ ≠ η) ∧
    IsLeast {t : ℝ | 0 < t ∧ SongTransfers S t a a} T ∧
    Λ = {r | ∃ t : ℝ, (∃ b, SongTransfers S t a b) ∧ ((t / T : ℝ) : TimeCircle) = r}
  simp only [hsupp, htransfer]
  exact and_congr hconnected Iff.rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro Λ
  have hgrids :
      (∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), Λ = songCayleyGrid h) ↔
        ∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), Λ = (grid h : Set TimeCircle) := by
    refine exists_congr fun h => and_congr_right fun hh => ?_
    have hpos : 0 < h := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
      omega
    rw [songCayleyGrid_eq h hpos]
  have hinput := and_congr (songCayleyInput_iff Λ) (songCayleyRealizable_iff Λ)
  exact (hinput.trans (SongQuestion4.question4_cayley_classification.{0} Λ)).trans hgrids.symm
