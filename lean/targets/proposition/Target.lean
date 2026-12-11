import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (N m : ℕ) (gamma : Fin m → ℝ)
    (jump : Fin m → Matrix (Fin N) (Fin N) ℂ),
    0 < N →
    (∀ k, 0 ≤ gamma k) →
    (∀ k, Matrix.trace (jump k) = 0) →
    (∀ j k, Matrix.trace (Matrix.conjTranspose (jump j) * jump k) =
      (if j = k then 1 else 0)) →
    let scale : ℝ := Finset.sum Finset.univ gamma
    0 < scale →
    let generator : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ :=
      fun X =>
        Finset.sum Finset.univ (fun k : Fin m =>
          let L := jump k
          let Ldagger := Matrix.conjTranspose L
          (gamma k : ℂ) •
            (L * X * Ldagger - (1 / 2 : ℂ) •
              (Ldagger * L * X + X * (Ldagger * L))))
    ∀ (lam : ℂ) (X : Matrix (Fin N) (Fin N) ℂ),
      X ≠ 0 → generator X = lam • X →
        ‖1 + lam / (scale : ℂ)‖ ≤ 1
