import JGraph
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Polynomial identities on the interior concentration spaces

The ambient coordinates are those of JP.joint. We use K = P Q P.
The interior space is defined from P,Q alone, independently of H and
of either interpolant. The result holds on every vector of this space,
including sums across different spectral parameters.
-/
noncomputable section

open Polynomial Module.End
namespace Q.J

variable {q : ℝ} {x b c y e f : ℤ}

def interiorSpace (q : ℝ) (x b c y e f : ℤ) : Submodule ℝ (V (axis b f e c)) :=
  ⨆ a : Set.Ioo (0 : ℝ) 1, JP.joint (P q x b c e f) (cut _ y) 0 a.val 0

def compression (q : ℝ) (x b c y e f : ℤ) : Module.End ℝ (V (axis b f e c)) :=
  P q x b c e f * cut _ y * P q x b c e f

def OperatorValues (q : ℝ) (x b c y e f : ℤ) (p r : ℝ[X]) : Prop :=
  let H := op q x b c y e f
  let K := compression q x b c y e f
  let W := interiorSpace q x b c y e f
  ∀ v ∈ W, H v ∈ W ∧ K v ∈ W ∧ H v = aeval K p v ∧ K v = aeval H r v

/-- A concentration vector is already an eigenvector of the Heun operator.
No simultaneous diagonalisation is assumed. -/
theorem interior_joint (hq : 0 < q) (h : SixJ.Legal x b c y e f)
    (a : Set.Ioo (0 : ℝ) 1) (v : V (axis b f e c))
    (hv : v ∈ JP.joint (P q x b c e f) (cut _ y) 0 a.val 0) (hne : v ≠ 0) :
    ∃ u : ℝ, 0 < law q x b c y e f a.val u ∧ op q x b c y e f v = u • v := by
  obtain ⟨u, dim, _⟩ := gram_label hq h a.property.1 a.property.2
  let W := JP.joint (P q x b c e f) (cut _ y) 0 a.val 0
  let U := JP.joint (P q x b c e f) (cut _ y) (op q x b c y e f) a.val u
  have he : U = W := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ dim
    intro w hw
    obtain ⟨hp, hk, _⟩ := JP.mem.mp hw
    exact JP.mem.mpr ⟨hp, hk, by simp⟩
  have hu : v ∈ U := he.symm ▸ (show v ∈ W from hv)
  refine ⟨u, ?_, (JP.mem.mp hu).2.2⟩
  rw [law, ite_eq_left (show 0 < a.val ∧ a.val < 1 from a.property), dim]
  exact Module.finrank_pos_iff.mpr ⟨⟨⟨v, hv⟩, 0, fun h0 => hne (congrArg Subtype.val h0)⟩⟩

theorem interior_operators (hq : 0 < q) (h : SixJ.Legal x b c y e f) {p r : ℝ[X]}
    (hi : ∀ a u, 0 < law q x b c y e f a u → p.eval a = u ∧ r.eval u = a) :
    OperatorValues q x b c y e f p r := by
  let H := op q x b c y e f
  let K := compression q x b c y e f
  let W := interiorSpace q x b c y e f
  let T := fun a : Set.Ioo (0 : ℝ) 1 => JP.joint (P q x b c e f) (cut _ y) 0 a.val 0
  intro v hv
  refine Submodule.iSup_induction T (motive := fun w =>
    H w ∈ W ∧ K w ∈ W ∧ H w = aeval K p w ∧ K w = aeval H r w) hv ?_ ?_ ?_
  · intro a w hw
    by_cases hz : w = 0
    · simp [hz]
    obtain ⟨u, hu, hH⟩ := interior_joint hq h a w hw hz
    change H w = u • w at hH
    have hK : K w = a.val • w := by
      obtain ⟨hp, hk, _⟩ := JP.mem.mp hw
      simp only [K, compression, Module.End.mul_apply, hp, hk]
    have hw' : w ∈ W := (le_iSup T a : T a ≤ W) hw
    obtain ⟨hp, hr⟩ := hi a.val u hu
    rw [aeval_apply_of_mem_apply_eq_smul (p := p) hK,
        aeval_apply_of_mem_apply_eq_smul (p := r) hH, hp, hr, hH, hK]
    exact ⟨W.smul_mem _ hw', W.smul_mem _ hw', rfl, rfl⟩
  · simp
  · rintro v w ⟨hv, hv', hvp, hvr⟩ ⟨hw, hw', hwp, hwr⟩
    simp only [map_add]
    exact ⟨W.add_mem hv hw, W.add_mem hv' hw', congrArg₂ (· + ·) hvp hwp,
      congrArg₂ (· + ·) hvr hwr⟩

/-- The common polynomials, including uniqueness from the X cut alone. -/
theorem operator_calibration (hq : 0 < q) (h : SixJ.Legal x b c y e f) :
    ∃ p r : ℝ[X], p.degree < (minSlack x b c y e f : WithBot ℕ) ∧
      r.degree < (minSlack x b c y e f : WithBot ℕ) ∧
      (∀ a u, (0 < law q x b c y e f a u ∨ 0 < law q b x c e y f a u ∨
        0 < law q c x b f y e a u) → p.eval a = u ∧ r.eval u = a) ∧
      OperatorValues q x b c y e f p r ∧ OperatorValues q b x c e y f p r ∧
      OperatorValues q c x b f y e p r ∧
      ∀ p' r' : ℝ[X], p'.degree < (minSlack x b c y e f : WithBot ℕ) →
        r'.degree < (minSlack x b c y e f : WithBot ℕ) →
        (∀ a u, 0 < law q x b c y e f a u → p'.eval a = u ∧ r'.eval u = a) →
        p' = p ∧ r' = r := by
  obtain ⟨p,r,hp,hr,hv⟩ := common_calibration hq h
  refine ⟨p,r,hp,hr,hv, interior_operators hq h (fun a u ha => hv a u (.inl ha)),
    interior_operators hq h.xb (fun a u ha => hv a u (.inr (.inl ha))),
    interior_operators hq h.bc.xb (fun a u ha => hv a u (.inr (.inr ha))), ?_⟩
  intro p' r' hp' hr' hv'
  obtain ⟨S,g,hs,_,hg,hx,_,_⟩ := joint_graph hq h
  have hpos (a : ℝ) (ha : a ∈ S) : 0 < law q x b c y e f a (g a) := by
    rw [hx, ite_eq_left ⟨ha, rfl⟩]
    exact Nat.zero_lt_one
  rw [← hs] at hp hr hp' hr'
  constructor
  · apply eq_of_degrees_lt_of_eval_finset_eq S hp' hp
    intro a ha
    have h₁ := hpos a ha
    exact (hv' _ _ h₁).1.trans (hv _ _ (.inl h₁)).1.symm
  · apply eq_of_degrees_lt_of_eval_index_eq S hg hr' hr
    intro a ha
    have h₁ := hpos a ha
    exact (hv' _ _ h₁).2.trans (hv _ _ (.inl h₁)).2.symm

#print axioms interior_joint
#print axioms interior_operators
#print axioms operator_calibration
end Q.J
end
