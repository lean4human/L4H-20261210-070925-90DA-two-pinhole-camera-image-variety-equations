import Mathlib

open Matrix

/-- The signed maximal minor obtained by deleting column j. -/
noncomputable def TwoPinholeImage.signedCofactor {R : Type*} [CommRing R] {d : ℕ}
    (M : Matrix (Fin d) (Fin (d + 1)) R) (j : Fin (d + 1)) : R :=
  (-1) ^ (j.val) * (M.submatrix id j.succAbove).det

/-- Domain of the rational imaging map, where both camera images are defined. -/
noncomputable def TwoPinholeImage.ImagingDomain (n : ℕ) :=
  {s : (Fin n → (Projectivization ℂ (Fin 4 → ℂ))) × (Fin 2 → (Projectivization ℂ (Matrix (Fin 3) (Fin 4) ℂ))) //
    ∀ j : Fin n, ∀ i : Fin 2, (s.2 i).rep *ᵥ (s.1 j).rep ≠ 0}

/-- Definition 4.1 with N = 3 and m = (2,2), on its domain of definition. -/
noncomputable def TwoPinholeImage.theta {n : ℕ}
    (s : TwoPinholeImage.ImagingDomain n) :
    (Fin n → Fin 2 → Projectivization ℂ (Fin 3 → ℂ)) :=
  fun j i => Projectivization.mk ℂ ((s.val.2 i).rep *ᵥ (s.val.1 j).rep) (s.property j i)

/-- Homogeneous coordinates for all 2n image points, using Mathlib representatives. -/
noncomputable def TwoPinholeImage.coordinates {n : ℕ}
    (p : (Fin n → Fin 2 → Projectivization ℂ (Fin 3 → ℂ))) :
    ((Fin n × Fin 2) × Fin 3) → ℂ :=
  fun k => (p k.1.1 k.1.2).rep k.2

/-- A polynomial separately homogeneous in each of the 2n projective blocks. -/
def TwoPinholeImage.Multihomogeneous {n : ℕ}
    (f : (MvPolynomial ((Fin n × Fin 2) × Fin 3) ℂ)) : Prop :=
  ∃ degree : Fin n × Fin 2 → ℕ, ∀ b : Fin n × Fin 2,
    f.IsWeightedHomogeneous (fun k => if k.1 = b then (1 : ℕ) else 0) (degree b)

/-- Zariski closure in the product of projective spaces, by multihomogeneous vanishing. -/
noncomputable def TwoPinholeImage.imageClosure (n : ℕ) :
    Set ((Fin n → Fin 2 → Projectivization ℂ (Fin 3 → ℂ))) :=
  {p | ∀ f : (MvPolynomial ((Fin n × Fin 2) × Fin 3) ℂ),
    TwoPinholeImage.Multihomogeneous f →
    (∀ s : TwoPinholeImage.ImagingDomain n,
      MvPolynomial.eval (TwoPinholeImage.coordinates (TwoPinholeImage.theta s)) f = 0) →
    MvPolynomial.eval (TwoPinholeImage.coordinates p) f = 0}

/-- The n by 9 Segre matrix: x-coordinate first, y-coordinate second. -/
noncomputable def TwoPinholeImage.segreMatrix {n : ℕ}
    (p : (Fin n → Fin 2 → Projectivization ℂ (Fin 3 → ℂ))) : Matrix (Fin n) (Fin 9) ℂ :=
  fun j k => (p j 0).rep ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm k).1 *
    (p j 1).rep ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm k).2

/-- Column vectorization: the entry F(b,a) pairs with x(a)y(b). -/
noncomputable def TwoPinholeImage.cofactorMatrix {n : ℕ}
    (p : (Fin n → Fin 2 → Projectivization ℂ (Fin 3 → ℂ))) (I : Fin 8 ↪ Fin n) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun b a =>
    TwoPinholeImage.signedCofactor
      ((TwoPinholeImage.segreMatrix p).submatrix I id) (finProdFinEquiv (a,b))

/-- Every 9 by 9 Segre minor and every eight-point cofactor determinant vanish. -/
def TwoPinholeImage.equations {n : ℕ}
    (p : (Fin n → Fin 2 → Projectivization ℂ (Fin 3 → ℂ))) : Prop :=
  (∀ J : Fin 9 ↪ Fin n, Matrix.det ((TwoPinholeImage.segreMatrix p).submatrix J id) = 0) ∧
  (∀ I : Fin 8 ↪ Fin n, Matrix.det (TwoPinholeImage.cofactorMatrix p I) = 0)

/-- The set-theoretic question in Example 4.6 for every configuration with n > 8. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 9 ≤ n →
    ∀ p : (Fin n → Fin 2 → Projectivization ℂ (Fin 3 → ℂ)),
      p ∈ TwoPinholeImage.imageClosure n ↔ TwoPinholeImage.equations p
