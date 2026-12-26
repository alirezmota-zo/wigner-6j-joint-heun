import Mathlib.FieldTheory.Separable
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomials of two simple arms
The empty set gives polynomial 1. Every gcd below is monic over ℝ.
-/

noncomputable section
namespace ArmFactors
open Polynomial Finset

def points (S : Finset ℝ) : ℝ[X] := ∏ x ∈ S, (X - C x)

theorem points_monic (S : Finset ℝ) : (points S).Monic :=
  monic_prod_X_sub_C id S

theorem points_squarefree (S : Finset ℝ) : Squarefree (points S) := by
  have hs : (points S).Splits := Splits.prod (fun x _ => Splits.X_sub_C x)
  apply Separable.squarefree
  apply (nodup_roots_iff_of_splits (points_monic S).ne_zero hs).mp
  rw [points, roots_prod_X_sub_C]
  exact S.nodup

theorem points_coprime {S T : Finset ℝ} (hd : Disjoint S T) :
    IsCoprime (points S) (points T) := by
  apply IsCoprime.prod_left
  intro x hx
  apply IsCoprime.prod_right
  intro y hy
  have hn : x ≠ y := by
    intro h
    subst y
    exact disjoint_left.mp hd hx hy
  exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hn).isUnit

theorem split_points {p : ℝ[X]} (hm : p.Monic) (hs : p.Splits)
    (hh : ∀ x, p.rootMultiplicity x ≤ 1) : p = points p.roots.toFinset := by
  have hd : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    exact hh x
  rw [points, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr hd]
  exact hs.eq_prod_roots_of_monic hm

theorem points_extract {A S : Finset ℝ} (hs : S ⊆ A) :
    points A = points S * points (A \ S) := by
  have hd : Disjoint S (A \ S) := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [points, points, points, ← prod_union hd, union_sdiff_of_subset hs]

/-- The full factorization, including the gcd, squarefreeness, pairwise
coprimality, and the two characteristic polynomials of the arms. -/
structure Factors (p q h : ℝ[X]) (S : Finset ℝ) : Prop where
  common : GCDMonoid.gcd p q = points S
  monic : (points S).Monic
  squarefree : Squarefree (points S)
  residual : ∃ a b : ℝ[X], a.Monic ∧ b.Monic ∧ Squarefree a ∧ Squarefree b ∧
    IsCoprime (points S) a ∧ IsCoprime (points S) b ∧ IsCoprime a b ∧
    p = points S * a ∧ q = points S * b ∧ h = points S ^ 2 * a * b

theorem of_arms {p q h : ℝ[X]} {S : Finset ℝ}
    (hp : p.Monic) (hq : q.Monic) (he : h = p * q) (hs : h.Splits)
    (hl : ∀ x, p.rootMultiplicity x ≤ 1) (hr : ∀ x, q.rootMultiplicity x ≤ 1)
    (hd : ∀ x, h.rootMultiplicity x = 2 ↔ x ∈ S) : Factors p q h S := by
  classical
  have hs' : p.Splits ∧ q.Splits := (splits_mul hp.ne_zero hq.ne_zero).mp (he ▸ hs)
  let A := p.roots.toFinset
  let B := q.roots.toFinset
  have hinter : ∀ x, x ∈ S ↔ x ∈ A ∧ x ∈ B := by
    intro x
    rw [← hd, he, rootMultiplicity_mul (mul_ne_zero hp.ne_zero hq.ne_zero)]
    change _ ↔ x ∈ p.roots.toFinset ∧ x ∈ q.roots.toFinset
    rw [Multiset.mem_toFinset, Multiset.mem_toFinset, ← Multiset.count_pos,
      ← Multiset.count_pos, count_roots, count_roots]
    have := hl x
    have := hr x
    omega
  let a := points (A \ S)
  let b := points (B \ S)
  have hp' : p = points S * a :=
    (split_points hp hs'.1 hl).trans (points_extract (A := A) (fun x hx => ((hinter x).mp hx).1))
  have hq' : q = points S * b :=
    (split_points hq hs'.2 hr).trans (points_extract (A := B) (fun x hx => ((hinter x).mp hx).2))
  have ha : IsCoprime (points S) a :=
    points_coprime (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  have hb : IsCoprime (points S) b :=
    points_coprime (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  have hab : IsCoprime a b := by
    apply points_coprime
    apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 ((hinter x).mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩)
  have hg : GCDMonoid.gcd a b = 1 := by
    rw [← _root_.normalize_gcd, normalize_eq_one]
    exact hab.isRelPrime (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  refine ⟨?_, points_monic _, points_squarefree _, a, b, points_monic _, points_monic _,
    points_squarefree _, points_squarefree _, ha, hb, hab, hp', hq', ?_⟩
  · rw [hp', hq', _root_.gcd_mul_left, (points_monic S).normalize_eq_self, hg, mul_one]
  · rw [he, hp', hq']
    ring

#print axioms points_monic
#print axioms points_squarefree
#print axioms points_coprime
#print axioms split_points
#print axioms points_extract
#print axioms of_arms
end ArmFactors
end
