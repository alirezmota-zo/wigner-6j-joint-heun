import JCorner
import JNCyclic

/-!
# Final finite-dimensional step of the kernel argument

The input map is only used on the range of the X cut. No intertwiner
for the two concentration operators is imported as a proof step.
The analytical construction of the input map is outside this file.
-/
noncomputable section
open Finset
namespace Q.J
variable {q : ℝ} {x b c y e f : ℤ} {n : ℕ}

theorem upC_pos (hq : 0 < q) (h : Oriented n x b c y e f)
    (i : ℕ) (hi : i + 1 < n) : 0 < JB.upC q x b c y e f i := by
  have := h.slack
  have := h.hxb
  have := h.hbc
  unfold JB.upC JB.up
  rw [show (-(x-e)+ -(b-y)+ -(x+e)+ -(b+y))/2 + 2*(i:ℤ) + 2 =
      -(x+b-2*i-2) by omega, JB.D_neg hq, JB.D_sub hq]
  exact mul_pos (by unfold JB.kappa; positivity)
    (mul_pos (B_pos hq (by omega)) (B_pos hq (by omega)))

/-- A map into the high C corner, intertwining the actual Heun operators,
vanishes there if the constant endpoint row annihilates its image. -/
theorem cyclic_high (hq : 0 < q) (h : Oriented n x b c y e f)
    (D : V (axis b f e c) → V (axis x e y b))
    (hR : ∀ v, P q x b c e f v = v → (1-P q c x b y e) (D v) = D v)
    (hH : ∀ v, P q x b c e f v = v →
      op q c x b f y e (D v) = D (op q x b c y e f v))
    (hz : ∀ v, P q x b c e f v = v → FC q x b c y e f 0 ⬝ᵥ D v = 0)
    (v : V (axis b f e c)) (hp : P q x b c e f v = v) : D v = 0 := by
  have allzero (i : ℕ) (hi : i < n) (w : V (axis b f e c))
      (hw : P q x b c e f w = w) : FC q x b c y e f i ⬝ᵥ D w = 0 := by
    induction i using Nat.strong_induction_on generalizing w with
    | h i ih =>
      cases i with
      | zero => exact hz _ hw
      | succ j =>
        have hrec : op q c x b f y e (FC q x b c y e f j) =
            JB.loC q x b c y e f j • FC q x b c y e f (j-1) +
            JB.diagC q x b c y e f j • FC q x b c y e f j +
            JB.upC q x b c y e f j • FC q x b c y e f (j+1) := by
          apply heun_step q (-(x-e)) (-(b-y)) (-(x+e)) (-(b+y)) c f _ _ _ _ (FC_B q x b c y e f)
          rw [show (-(x-e)+ -(b-y)+ -(x+e)+ -(b+y))/2 = -(x+b) by omega]
          exact high_action hq h
        have hm : P q x b c e f (op q x b c y e f w) = op q x b c y e f w := by
          rw [← op_P hq h.toLegal, hw]
        have he := op_symmetric q c x b f y e (FC q x b c y e f j) (D w)
        rw [hH w hw, hrec] at he
        simp only [add_dotProduct, smul_dotProduct, smul_eq_mul,
          ih j (by omega) (by omega) _ hm, ih j (by omega) (by omega) _ hw,
          ih (j-1) (by omega) (by omega) _ hw, mul_zero, zero_add] at he
        exact (mul_eq_zero.mp he).resolve_left (upC_pos hq h j hi).ne'
  obtain ⟨u,hu⟩ := (chartH hq h).covers (D v) (hR v hp)
  apply dotProduct_self_eq_zero.mp
  conv_lhs => lhs; rw [← hu, pack_apply]
  rw [sum_dotProduct]
  exact sum_eq_zero fun i _ => by
    rw [smul_dotProduct, frC, smul_dotProduct, allzero _ i.rev.isLt _ hp, smul_zero, smul_zero]

/-- The finite cyclic argument for the X and high C corners.
The scalar functional ℓ on X absorbs the relative weight normalization.
Only its two evaluations on the active subspace are needed. -/
theorem mark_from_constant_row (hq : 0 < q) (h : Oriented n x b c y e f)
    (R : V (axis b f e c) →ₗ[ℝ] V (axis x e y b)) (ℓ : V (axis b f e c) →ₗ[ℝ] ℝ)
    (hR : ∀ v, P q x b c e f v = v → (1-P q c x b y e) (R v) = R v)
    (hH : ∀ v, P q x b c e f v = v →
      op q c x b f y e (R v) = R (op q x b c y e f v))
    (h₀ : ∀ v, P q x b c e f v = v → ℓ v = FC q x b c y e f 0 ⬝ᵥ R v)
    (h₁ : ∀ v, P q x b c e f v = v → ℓ (P q x b c e f (cut _ y v)) =
      FC q x b c y e f 0 ⬝ᵥ (1-P q c x b y e) ((1-cut _ f) (R v))) :
    ∀ v, P q x b c e f v = v →
      R (P q x b c e f (cut _ y v)) = (1-P q c x b y e) ((1-cut _ f) (R v)) := by
  let D := fun v => R (P q x b c e f (cut _ y v)) -
    (1-P q c x b y e) ((1-cut _ f) (R v))
  have hK (v) := P_idem hq (par h.toLegal) x (cut _ y v)
  have hC (v) : (1-P q c x b y e) ((1-P q c x b y e) v) = (1-P q c x b y e) v := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub,
      P_idem hq (par h.toLegal.bc.xb), sub_self, sub_zero]
  have hP (v) : op q c x b f y e ((1-P q c x b y e) v) =
      (1-P q c x b y e) (op q c x b f y e v) := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, op_P hq h.toLegal.bc.xb]
  have hQ (v) : op q c x b f y e ((1-cut _ f) v) =
      (1-cut _ f) (op q c x b f y e v) := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, op_cut hq h.toLegal.bc.xb]
  intro v hv
  apply sub_eq_zero.mp
  apply cyclic_high hq h D _ _ _ v hv
  · intro w _
    unfold D
    rw [map_sub, hR _ (hK w), hC]
  · intro w hw
    unfold D
    rw [map_sub, hH _ (hK w), op_P hq h.toLegal, op_cut hq h.toLegal, hP, hQ, hH w hw]
  · intro w hw
    unfold D
    rw [dotProduct_sub, ← h₀ _ (hK w), h₁ _ hw, sub_self]

#print axioms upC_pos
#print axioms cyclic_high
#print axioms mark_from_constant_row
end Q.J
end
