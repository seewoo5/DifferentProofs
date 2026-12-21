module

public import DifferentProofs.ModularGroup.Defs
public import DifferentProofsForMathlib.GroupTheory.Coprod.CoprodI
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.Data.ZMod.Basic

/-! # The canonical surjection from the free product onto the modular group -/

@[expose] public section

open Matrix SpecialLinearGroup Monoid.CoprodI
open scoped MatrixGroups

namespace ModularGroup

/-! ### The generators `B` and `C` -/

/-- The image of `S = !![0, -1; 1, 0]` in `PSL(2, ℤ)`. -/
abbrev B : PSL(2, ℤ) := S

/-- The image of `T S = !![1, -1; 1, 0]` in `PSL(2, ℤ)`. -/
abbrev C : PSL(2, ℤ) := ↑(T * S)

lemma coe_neg_one : ((-1 : SL(2, ℤ)) : PSL(2, ℤ)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr <| Subgroup.mem_center_iff.mpr fun _ ↦ by
    rw [mul_neg_one, neg_one_mul]

lemma B_sq : B ^ 2 = 1 := by
  rw [← QuotientGroup.mk_pow, show S ^ 2 = -1 by decide, coe_neg_one]

lemma C_pow_three : C ^ 3 = 1 := by
  rw [← QuotientGroup.mk_pow, show (T * S) ^ 3 = -1 by decide, coe_neg_one]

lemma C_mul_B : C * B = T := by
  rw [← QuotientGroup.mk_mul, show T * S * S = -1 * T by decide, QuotientGroup.mk_mul, coe_neg_one,
    one_mul]

/-- The homomorphism `Multiplicative (ZMod n) →* G` sending `ofAdd 1` to an element `g` with
`g ^ n = 1`. -/
noncomputable def cycHom {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  AddMonoidHom.toMultiplicativeLeft <| ZMod.lift n
    ⟨zmultiplesHom _ (Additive.ofMul g), congrArg Additive.ofMul ((zpow_natCast g n).trans hg)⟩

lemma cycHom_ofAdd_intCast {G : Type*} [Group G] (n : ℕ) (g : G) (hg : g ^ n = 1) (k : ℤ) :
    cycHom n g hg (.ofAdd k) = g ^ k :=
  congrArg Additive.toMul (ZMod.lift_coe _ _ _)

/-- The two factors of the free product, `C₂` at `false` and `C₃` at `true`. -/
abbrev Cyc : Bool → Type
  | false => Multiplicative (ZMod 2)
  | true => Multiplicative (ZMod 3)

instance (i : Bool) : Group (Cyc i) := by cases i <;> infer_instance

/-- The generator of `C₂` goes to `B`, and that of `C₃` to `C`. -/
noncomputable def toPSL : ∀ i, Cyc i →* PSL(2, ℤ)
  | false => cycHom 2 B B_sq
  | true => cycHom 3 C C_pow_three

lemma toPSL_false_one : toPSL false (.ofAdd 1) = B :=
  (cycHom_ofAdd_intCast 2 B B_sq 1).trans (zpow_one B)

lemma toPSL_true_one : toPSL true (.ofAdd 1) = C :=
  (cycHom_ofAdd_intCast 3 C C_pow_three 1).trans (zpow_one C)

lemma toPSL_true_two : toPSL true (.ofAdd 2) = C⁻¹ := by
  rw [show (2 : ZMod 3) = ((-1 : ℤ) : ZMod 3) by decide]
  exact (cycHom_ofAdd_intCast 3 C C_pow_three (-1)).trans (zpow_neg_one C)

/-- The homomorphism `C₂ ∗ C₃ →* PSL(2, ℤ)` is surjective, because `S` and `T = C B` generate
`SL(2, ℤ)`. -/
theorem lift_toPSL_surjective : Function.Surjective (lift toPSL) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff,
    ← Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (Subgroup.center SL(2, ℤ))),
    ← SL2Z_generators, MonoidHom.map_closure, Subgroup.closure_le, Set.image_pair]
  have hB : B ∈ (lift toPSL).range := ⟨of (i := false) (.ofAdd 1),
    (lift_of _ _).trans toPSL_false_one⟩
  rintro _ (rfl | rfl)
  · exact hB
  · rw [QuotientGroup.mk'_apply, ← C_mul_B]
    exact mul_mem ⟨of (i := true) (.ofAdd 1), (lift_of _ _).trans toPSL_true_one⟩ hB

end ModularGroup
