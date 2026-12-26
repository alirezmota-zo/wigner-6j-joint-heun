import ArmFactors
import JointCharpolyTriality
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Actual Heun arm restrictions
The spaces below are the 1 and 0 eigenspaces of the cut projection.
We use actual restricted linear maps, including on zero-dimensional arms.
-/
noncomputable section
open Module.End
namespace JointDoublet

variable {ι : Type*} {P H : E ι}

def arm (P H : E ι) (hc : ∀ v, H (P v) = P (H v)) (a : ℝ) :
    Module.End ℝ (P.eigenspace a) :=
  H.restrict (by
    intro v hv
    rw [mem_eigenspace_iff] at hv ⊢
    rw [← hc, hv, map_smul])

def armSplit (P : E ι) (hp : ∀ v, P (P v) = P v) :
    X ι ≃ₗ[ℝ] P.eigenspace 1 × P.eigenspace 0 where
  toFun v := (⟨P v, mem_eigenspace_iff.mpr (by rw [hp, one_smul])⟩,
    ⟨v - P v, mem_eigenspace_iff.mpr (by rw [map_sub, hp, sub_self, zero_smul])⟩)
  invFun x := (x.1 : X ι) + (x.2 : X ι)
  left_inv v := by simp
  right_inv x := by
    obtain ⟨v,w⟩ := x
    have hv := mem_eigenspace_iff.mp v.property
    have hw := mem_eigenspace_iff.mp w.property
    simp only [one_smul] at hv
    simp only [zero_smul] at hw
    apply Prod.ext
    · apply Subtype.ext
      change P ((v : X ι) + w) = v
      rw [map_add, hv, hw, add_zero]
    · apply Subtype.ext
      change (v : X ι) + w - P ((v : X ι) + w) = w
      rw [map_add, hv, hw, add_zero, add_sub_cancel_left]
  map_add' v w := by
    apply Prod.ext <;> apply Subtype.ext
    · exact map_add P v w
    · change v + w - P (v + w) = v - P v + (w - P w)
      rw [map_add]
      abel
  map_smul' a v := by
    apply Prod.ext <;> apply Subtype.ext
    · exact map_smul P a v
    · change a • v - P (a • v) = a • (v - P v)
      rw [map_smul, smul_sub]

theorem arm_conj (hp : ∀ v, P (P v) = P v) (hc : ∀ v, H (P v) = P (H v)) :
    (armSplit P hp).conj H = (arm P H hc 1).prodMap (arm P H hc 0) := by
  apply LinearMap.ext
  rintro ⟨v,w⟩
  apply (armSplit P hp).symm.injective
  change (armSplit P hp).symm ((armSplit P hp) (H ((v : X ι) + (w : X ι)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact map_add H (v : X ι) (w : X ι)

variable [Fintype ι]

theorem arm_charpoly (hp : ∀ v, P (P v) = P v) (hc : ∀ v, H (P v) = P (H v)) :
    H.charpoly = (arm P H hc 1).charpoly * (arm P H hc 0).charpoly := by
  rw [← (armSplit P hp).charpoly_conj H, arm_conj hp hc, LinearMap.charpoly_prodMap]

theorem sector_le_arm (hc : ∀ v, H (P v) = P (H v)) (a μ : ℝ) :
    Module.finrank ℝ (sector P H a μ) ≤ (arm P H hc a).charpoly.rootMultiplicity μ := by
  let F : sector P H a μ →ₗ[ℝ] (arm P H hc a).eigenspace μ :=
    { toFun := fun v => ⟨⟨v, v.property.1⟩, mem_eigenspace_iff.mpr
        (Subtype.ext (mem_eigenspace_iff.mp v.property.2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective F := by
    intro v w h
    exact Subtype.ext (congrArg (fun z : (arm P H hc a).eigenspace μ =>
      ((z : P.eigenspace a) : X ι)) h)
  exact (LinearMap.finrank_le_finrank_of_injective hinj).trans
    (LinearMap.finrank_eigenspace_le _ _)

theorem simple_armpolys (hp : ∀ v, P (P v) = P v) (hc : ∀ v, H (P v) = P (H v))
    (hsym : Symmetric H) (hs : ∀ μ, SimpleSides P H μ) (μ : ℝ) :
    (arm P H hc 1).charpoly.rootMultiplicity μ ≤ 1 ∧
    (arm P H hc 0).charpoly.rootMultiplicity μ ≤ 1 := by
  have he := (rootMultiplicity_eq_dim H hsym μ).2
  rw [arm_charpoly hp hc, Polynomial.rootMultiplicity_mul
    (mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero),
    split_dimension P H μ hp hc] at he
  have h₁ := sector_le_arm hc 1 μ
  have h₀ := sector_le_arm hc 0 μ
  have hd₁ := sector_dim (a := 1) (hs μ)
  have hd₀ := sector_dim (a := 0) (hs μ)
  omega

theorem arm_factors (hp : ∀ v, P (P v) = P v) (hc : ∀ v, H (P v) = P (H v))
    (hsym : Symmetric H) (hs : ∀ μ, SimpleSides P H μ) (S : Finset ℝ)
    (hh : ∀ μ, H.charpoly.rootMultiplicity μ = 2 ↔ μ ∈ S) :
    ArmFactors.Factors (arm P H hc 1).charpoly (arm P H hc 0).charpoly H.charpoly S :=
  ArmFactors.of_arms (LinearMap.charpoly_monic _) (LinearMap.charpoly_monic _)
    (arm_charpoly hp hc) (rootMultiplicity_eq_dim H hsym 0).1
    (fun μ => (simple_armpolys hp hc hsym hs μ).1)
    (fun μ => (simple_armpolys hp hc hsym hs μ).2) hh

#print axioms arm_conj
#print axioms arm_charpoly
#print axioms sector_le_arm
#print axioms simple_armpolys
#print axioms arm_factors
end JointDoublet

namespace Q.J
open JointDoublet

/-- Both row and column decompositions of this exact signed and shifted chain. -/
def BothArms {q : ℝ} {x b c y e f : ℤ} (hq : 0 < q)
    (h : SixJ.Legal x b c y e f) (S : Finset ℝ) : Prop :=
  let H := op q x b c y e f
  let R := P q x b c e f
  let T := cut (axis b f e c) y
  ArmFactors.Factors (arm R H (op_P hq h) 1).charpoly (arm R H (op_P hq h) 0).charpoly
    H.charpoly S ∧
  ArmFactors.Factors (arm T H (op_cut hq h) 1).charpoly (arm T H (op_cut hq h) 0).charpoly
    H.charpoly S

theorem actual_arm_factors {q : ℝ} {x b c y e f : ℤ} (hq : 0 < q)
    (h : SixJ.Legal x b c y e f) {S : Finset ℝ}
    (hh : ∀ μ, (op q x b c y e f).charpoly.rootMultiplicity μ = 2 ↔ μ ∈ S) :
    BothArms hq h S :=
  ⟨arm_factors (P_idem hq (par h) x) (op_P hq h) (op_symmetric q x b c y e f)
    (fun _ => P_simpleSides hq h) S hh,
   arm_factors (cut_idem _ y) (op_cut hq h) (op_symmetric q x b c y e f)
    (fun _ => cut_simpleSides hq h) S hh⟩

/-- A single finite set supplies the same monic gcd for all six arm pairs.
Cases q = 1 and minSlack = 0 require no separate nonvanishing assumption. -/
theorem arm_gcd_triality {q : ℝ} {x b c y e f : ℤ} (hq : 0 < q)
    (h : SixJ.Legal x b c y e f) :
    ∃ S : Finset ℝ, S.card = minSlack x b c y e f ∧
      BothArms hq h S ∧ BothArms hq h.xb S ∧ BothArms hq h.bc.xb S := by
  obtain ⟨S, hs, hS⟩ := charpoly_doublet_triality hq h
  exact ⟨S, hs,
    actual_arm_factors hq h (fun μ => (hS μ).2.2.2.2.2.2.1),
    actual_arm_factors hq h.xb (fun μ => (hS μ).2.2.2.2.2.2.2.1),
    actual_arm_factors hq h.bc.xb (fun μ => (hS μ).2.2.2.2.2.2.2.2)⟩

#print axioms actual_arm_factors
#print axioms arm_gcd_triality
end Q.J
end
