module

public import DifferentProofs.InfinitudeOfPrimes.Defs
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.Data.Set.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

open Function Topology

namespace InfinitudeOfPrimes.Furstenberg

/-- Furstenberg's topology on `ℤ`: a set is open when it contains,
around each of its points, a whole arithmetic progression. -/
@[instance_reducible]
def furstenbergTopology : TopologicalSpace ℤ where
  IsOpen U := ∀ a ∈ U, ∃ m : ℤ, m ≠ 0 ∧ ∀ n : ℤ, a + m * n ∈ U
  isOpen_univ := fun a ha ↦ ⟨1, by norm_num, fun n ↦ by simp⟩
  isOpen_inter s t hs ht := fun a ha ↦ by
    obtain ⟨ms, hms₁, hms₂⟩ := hs a ha.left
    obtain ⟨mt, hmt₁, hmt₂⟩ := ht a ha.right
    refine ⟨ms * mt, mul_ne_zero hms₁ hmt₁, fun n ↦ ⟨?_, ?_⟩⟩
    · convert hms₂ (mt * n) using 2
      ring
    · convert hmt₂ (ms * n) using 2
      ring
  isOpen_sUnion S hS := fun a ha ↦ by
    obtain ⟨t, htS, hta⟩ := Set.mem_sUnion.mp ha
    obtain ⟨m, hm₁, hm₂⟩ := hS t htS a hta
    exact ⟨m, hm₁, fun n ↦ Set.mem_sUnion_of_mem (hm₂ n) htS⟩

def arithmeticProgression (a m : ℤ) : Set ℤ := {a + m * n | n : ℤ}

lemma furstenbergTopology_open_infinite (U : Set ℤ) (hUnonempty : U.Nonempty)
    (hUopen : IsOpen[furstenbergTopology] U) : Infinite U := by
  obtain ⟨a, ha⟩ := hUnonempty
  obtain ⟨m, hm₁, hm₂⟩ := hUopen a ha
  let f : ℤ → U := fun n ↦ ⟨a + m * n, hm₂ n⟩
  have hf : Injective f := by
    unfold f
    have := Function.Injective.comp (add_right_injective a) (mul_right_injective₀ hm₁)
    intro x y hxy
    apply this
    grind
  exact Infinite.of_injective f hf

lemma arithmeticProgression_isOpen (a m : ℤ) (hm : m ≠ 0) :
    IsOpen[furstenbergTopology] (arithmeticProgression a m) := fun x hx ↦ by
  obtain ⟨s, hs⟩ := hx
  refine ⟨m, hm, fun n ↦ ?_⟩
  rw [arithmeticProgression]
  exact ⟨s + n, by rw [← hs]; ring⟩

lemma arithmeticProgression_isClosed (a m : ℤ) (hm : m ≠ 0) :
    IsClosed[furstenbergTopology] (arithmeticProgression a m) := by
  rw [← @isOpen_compl_iff]
  intro x hx
  refine ⟨m, hm, fun n ↦ ?_⟩
  rintro ⟨y, hy⟩
  exact hx ⟨y - n, by linear_combination hy⟩

lemma cover_ne_one_or_neg_one :
    ({-1, 1} : Set ℤ)ᶜ = ⋃ p : {p : ℕ | p.Prime}, arithmeticProgression 0 p := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := Int.exists_prime_and_dvd (by grind : x.natAbs ≠ 1)
    rw [Set.mem_iUnion]
    refine ⟨⟨p.natAbs, Int.prime_iff_natAbs_prime.mp hp⟩, ?_⟩
    · simp [arithmeticProgression]
      obtain ⟨a, ha⟩ := Int.natAbs_dvd.mpr hpx
      use a
      grind
  · intro hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨⟨p, hp⟩, n, hn⟩ := hx
    simp only [zero_add] at hn
    intro hx
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx] at hn
      have := Dvd.intro n hn
      rw [Int.natCast_dvd] at this
      simp at this
      exact hp.ne_one this
    · rw [hx] at hn
      have := Dvd.intro n hn
      rw [Int.natCast_dvd] at this
      simp at this
      exact hp.ne_one this

end InfinitudeOfPrimes.Furstenberg

open InfinitudeOfPrimes.Furstenberg in
theorem InfinitudeOfPrimes_Furstenberg : InfinitudeOfPrimes := by
  by_contra h
  rw [InfinitudeOfPrimes, Set.not_infinite] at h
  apply Set.Finite.to_subtype at h
  have h2' : IsClosed[furstenbergTopology] ({-1, 1} : Set ℤ)ᶜ := by
    have := @isClosed_iUnion_of_finite _ _ furstenbergTopology h _
      (fun p ↦ arithmeticProgression_isClosed 0 p (by simp [p.property.ne_zero]))
    simpa [cover_ne_one_or_neg_one]
  have h' : IsOpen[furstenbergTopology] {-1, 1}ᶜᶜ :=
    (@isOpen_compl_iff _ _ furstenbergTopology).mpr h2'
  simp only [Int.reduceNeg, compl_compl] at h'
  have hinf : Infinite ({-1, 1} : Set ℤ) :=
    furstenbergTopology_open_infinite ({-1, 1} : Set ℤ) (by simp) h'
  exact not_finite ({-1, 1} : Set ℤ)
