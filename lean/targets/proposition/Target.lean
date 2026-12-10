import Mathlib

open Matrix
open scoped Matrix.Norms.Operator

/-- Normalized times are real numbers modulo the integers. -/
abbrev SongCayleyTimeCircle := AddCircle (1 : ℝ)

/-- Condition (iv), evaluated on real lifts of points on the time circle. -/
def songCayleyInput (Λ : Set SongCayleyTimeCircle) : Prop :=
  Λ.Finite ∧ 0 ∈ Λ ∧
    ∀ x y : ℝ, (x : SongCayleyTimeCircle) ∈ Λ → (y : SongCayleyTimeCircle) ∈ Λ →
      ∃ q : ℚ, Real.cos (2 * Real.pi * (x - y)) = (q : ℝ)

/-- The underlying undirected graph of the oriented right-connection Cayley graph. -/
def songCayleyUnderlying {G : Type*} [Group G] (S : Set G)
    (hS : ∀ s ∈ S, s⁻¹ ∉ S) : SimpleGraph G where
  Adj x y := x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x hx
    have h₁ : (1 : G) ∈ S := by simpa only [inv_mul_cancel, or_self] using hx
    exact hS 1 h₁ (by simpa only [inv_one] using h₁)⟩

/-- The actual, unweighted signed adjacency, with the arc source as row index. -/
noncomputable def songCayleySkewAdj {G : Type*} [Group G] (S : Set G) : Matrix G G ℝ := by
  classical
  exact fun x y => (if x⁻¹ * y ∈ S then 1 else 0) - (if y⁻¹ * x ∈ S then 1 else 0)

noncomputable def songCayleyHermitian {G : Type*} [Group G] (S : Set G) : Matrix G G ℂ :=
  fun x y => Complex.I * (songCayleySkewAdj S x y : ℂ)

/-- Spectral support at a standard basis vector, expressed by eigenvectors. -/
def songCayleySupport {G : Type*} [Group G] [Fintype G] (S : Set G) (a : G) : Set ℝ :=
  {θ | ∃ w : G → ℂ, songCayleyHermitian S *ᵥ w = (θ : ℂ) • w ∧ w a ≠ 0}

/-- On an oriented Cayley graph, left translation and the phase-one property
identify a transfer from a to b with this full row shift. -/
noncomputable def songCayleyTransfer {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (S : Set G) (t : ℝ) (a b : G) : Prop :=
  NormedSpace.exp (t • songCayleySkewAdj S) =
    (fun x y => if x * (b⁻¹ * a) = y then 1 else 0 : Matrix G G ℝ)

/-- Realization at a nonstationary source, with the complete set of residues
at the minimum positive return period. -/
def songCayleyRealizable (Λ : Set SongCayleyTimeCircle) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
    (S : Set G) (a : G) (T : ℝ),
    (∃ hS : ∀ s ∈ S, s⁻¹ ∉ S, (songCayleyUnderlying S hS).Connected) ∧
    (∃ θ ∈ songCayleySupport S a, ∃ η ∈ songCayleySupport S a, θ ≠ η) ∧
    IsLeast {t : ℝ | 0 < t ∧ songCayleyTransfer S t a a} T ∧
    Λ = {r | ∃ t : ℝ, (∃ b, songCayleyTransfer S t a b) ∧
      ((t / T : ℝ) : SongCayleyTimeCircle) = r}

/-- The full grid of order h on the time circle. -/
def songCayleyGrid (h : ℕ) : Set SongCayleyTimeCircle :=
  {r | ∃ j : ℕ, j < h ∧ (((j : ℝ) / (h : ℝ) : ℝ) : SongCayleyTimeCircle) = r}

/-- Song, Question 4, connected oriented Cayley branch. -/
def wishpool_target_prop : Prop :=
  ∀ Λ : Set SongCayleyTimeCircle,
    (songCayleyInput Λ ∧ songCayleyRealizable Λ) ↔
      ∃ h ∈ ({1, 2, 3, 4, 6} : Set ℕ), Λ = songCayleyGrid h
