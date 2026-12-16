import AdjointDisk
import MatrixDual
import EnergyEstimate

open scoped Matrix InnerProductSpace

namespace DissipatorDisk

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι]

private abbrev E := EuclideanSpace ℂ n
private abbrev M := Matrix n n ℂ

private noncomputable abbrev clm :=
  Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)

theorem gram_clm (L : ι → M (n := n)) (γ : ι → ℝ) :
    clm (matrixGram L γ) = gram (fun k => clm (L k)) γ := by
  simp only [matrixGram, gram, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Matrix.star_eq_conjTranspose, map_mul, map_star]
  rfl

theorem matrixGenerator_apply_false (L : ι → M (n := n)) (γ : ι → ℝ) (X : M (n := n)) :
    matrixGenerator L γ false X =
      (∑ k, (γ k : ℂ) • (L k * X * (L k)ᴴ)) -
        (1 / 2 : ℂ) • (matrixGram L γ * X + X * matrixGram L γ) := by
  simp [matrixGenerator, leftRight]

theorem matrixGenerator_apply_true (L : ι → M (n := n)) (γ : ι → ℝ) (X : M (n := n)) :
    matrixGenerator L γ true X =
      (∑ k, (γ k : ℂ) • ((L k)ᴴ * X * L k)) -
        (1 / 2 : ℂ) • (matrixGram L γ * X + X * matrixGram L γ) := by
  simp [matrixGenerator, leftRight]

theorem dualAction_clm (L : ι → M (n := n)) (γ : ι → ℝ) (X : M (n := n)) :
    clm (matrixGenerator L γ true X) = dualAction (fun k => clm (L k)) γ (clm X) := by
  rw [matrixGenerator_apply_true]
  simp only [dualAction, map_sub, map_smul, map_sum, map_add, map_mul, gram_clm]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [← Matrix.star_eq_conjTranspose, map_star]
    ext x
    rfl

theorem disk_of_canonical_eigenpair (L : ι → M (n := n)) (γ : ι → ℝ)
    (hγ : ∀ k, 0 ≤ γ k) (hunit : ∀ k, ((L k)ᴴ * L k).trace = 1)
    (hscale : 0 < ∑ k, γ k) (lam : ℂ) (X : M (n := n)) (hX : X ≠ 0)
    (he : matrixGenerator L γ false X = lam • X) :
    ‖1 + lam / ((∑ k, γ k : ℝ) : ℂ)‖ ≤ 1 := by
  obtain ⟨Y, hY, hYe⟩ := exists_matrix_dual_eigenpair L γ lam X hX he
  let ν : ℝ := ∑ k, γ k
  have hY' : clm Y ≠ 0 := by
    intro hz
    exact hY ((clm (n := n)).injective (hz.trans (map_zero clm).symm))
  have hYe' : dualAction (fun k => clm (L k)) γ (clm Y) = star lam • clm Y := by
    rw [← dualAction_clm, hYe, map_smul]
  have hbounded (x : E (n := n)) (hx : ‖x‖ = 1) :
      energy (fun k => clm (L k)) γ x ≤ ν := by
    have hunitx := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow] at hunitx
    unfold energy ν
    apply Finset.sum_le_sum
    intro k hk
    calc
      γ k * ‖clm (L k) x‖ ^ 2 ≤ γ k * 1 := by
        apply mul_le_mul_of_nonneg_left _ (hγ k)
        rw [EuclideanSpace.norm_sq_eq]
        exact one_jump_bound (L k) (hunit k) (WithLp.ofLp x) hunitx.symm
      _ = γ k := mul_one _
  have hstar := disk_of_dual_eigenpair (fun k => clm (L k)) γ hγ ν hscale
    hbounded (clm Y) hY' (star lam) hYe'
  have hconj : star (1 + lam / (ν : ℂ)) = 1 + star lam / (ν : ℂ) := by
    simp only [Complex.star_def, map_add, map_div₀, map_one, Complex.conj_ofReal]
  rw [← hconj, norm_star] at hstar
  exact hstar

theorem matrixGenerator_as_sum (L : ι → M (n := n)) (γ : ι → ℝ) (X : M (n := n)) :
    matrixGenerator L γ false X =
      ∑ k, (γ k : ℂ) • (L k * X * (L k)ᴴ -
        (1 / 2 : ℂ) • (((L k)ᴴ * L k) * X + X * ((L k)ᴴ * L k))) := by
  simp only [matrixGenerator_apply_false, matrixGram, smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm]

end DissipatorDisk
