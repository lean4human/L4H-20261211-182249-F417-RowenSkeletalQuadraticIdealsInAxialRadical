import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (F A : Type) [Field F] [AddCommGroup A] [Module F A] [FaithfulSMul F A]
    (mul : A →ₗ[F] Module.End F A) (spectrum : Finset F) (X : Set A),
    let eigenspace := fun (a : A) (rho : F) => Module.End.eigenspace (mul a) rho
    let complementOfOne : A → Submodule F A := fun a =>
      sSup {W : Submodule F A | ∃ rho ∈ spectrum, rho ≠ 1 ∧ W = eigenspace a rho}
    IsUnit (2 : F) →
    (0 : F) ∈ spectrum →
    (1 : F) ∈ spectrum →
    (∀ rho ∈ spectrum, ∀ sigma ∈ spectrum, rho ≠ sigma → IsUnit (rho - sigma)) →
    (∀ x y : A, mul x y = mul y x) →
    X.Countable →
    (∀ W : Submodule F A, X ⊆ (W : Set A) →
      (∀ x ∈ W, ∀ y ∈ W, mul x y ∈ W) → W = ⊤) →
    (∀ a ∈ X, a ≠ 0 ∧ mul a a = a ∧
      sSup {W : Submodule F A | ∃ rho ∈ spectrum, W = eigenspace a rho} = ⊤) →
    let skeletalSpace : Submodule F A :=
      sInf {W : Submodule F A | ∃ a ∈ X, W = complementOfOne a}
    let axialRadical : Submodule F A :=
      sSup {I : Submodule F A | I ≤ skeletalSpace ∧ ∀ x : A, ∀ y ∈ I, mul x y ∈ I}
    ∀ Q : Submodule F A,
      Q ≤ skeletalSpace →
      (∀ x ∈ Q, ∀ y ∈ Q, ∀ z : A,
        mul x (mul y z) + mul y (mul x z) - mul (mul x y) z ∈ Q) →
      Q ≤ axialRadical
