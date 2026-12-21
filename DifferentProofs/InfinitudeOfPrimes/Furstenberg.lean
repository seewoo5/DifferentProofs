module

public import DifferentProofs.InfinitudeOfPrimes.Defs
public import Mathlib.Topology.Basic

/-!
# Infinitude of primes via Furstenberg's topology

The proof follows H. Furstenberg, *On the infinitude of primes*, Amer. Math. Monthly 62 (1955),
no. 5, 353; see also Aigner and Ziegler, *Proofs from THE BOOK*, Chapter 1, Sixth proof.

Call a set `U` of integers open when, around each of its points `a`, it contains a whole
arithmetic progression `a + mℤ` with `m ≠ 0` (`furstenbergTopology`). A nonempty open set is
then infinite (`infinite_of_nonempty_of_isOpen`). Each progression `a + mℤ` is open
(`arithmeticProgression_isOpen`) and also closed (`arithmeticProgression_isClosed`), because
every point outside it lies in a progression `x + mℤ` that misses it. Every integer other than
`±1` is divisible by a prime, so `ℤ \ {-1, 1}` is the union of the progressions `pℤ` over the
primes `p` (`compl_neg_one_one_eq_iUnion`). If there were only finitely many primes, this union
would be closed, so `{-1, 1}` would be a nonempty finite open set, a contradiction
(`InfinitudeOfPrimes_Furstenberg`).

The topology is not made an instance, since `ℤ` already carries mathlib's discrete topology:
statements refer to it as `IsOpen[furstenbergTopology]`, and proofs pass it to mathlib lemmas
explicitly. Furstenberg shows that `a + mℤ` is closed by writing its complement as the union of
the other residue classes modulo `m`; `arithmeticProgression_isClosed` checks directly that the
complement is open, which is the same observation.
-/

@[expose] public section

open Topology

namespace InfinitudeOfPrimes.Furstenberg

/-- Furstenberg's topology on `ℤ`: a set is open when it contains,
around each of its points, a whole arithmetic progression. -/
@[instance_reducible]
def furstenbergTopology : TopologicalSpace ℤ where
  IsOpen U := ∀ a ∈ U, ∃ m : ℤ, m ≠ 0 ∧ ∀ n : ℤ, a + m * n ∈ U
  isOpen_univ _ _ := ⟨1, one_ne_zero, fun _ ↦ trivial⟩
  isOpen_inter s t hs ht a ha := by
    obtain ⟨ms, hms, hs⟩ := hs a ha.1
    obtain ⟨mt, hmt, ht⟩ := ht a ha.2
    exact ⟨ms * mt, mul_ne_zero hms hmt, fun n ↦
      ⟨by simpa only [mul_assoc] using hs (mt * n),
        by simpa only [mul_assoc, mul_left_comm ms] using ht (ms * n)⟩⟩
  isOpen_sUnion S hS a := by
    rintro ⟨t, htS, hat⟩
    obtain ⟨m, hm, ht⟩ := hS t htS a hat
    exact ⟨m, hm, fun n ↦ ⟨t, htS, ht n⟩⟩

/-- The arithmetic progression `a + mℤ`. -/
def arithmeticProgression (a m : ℤ) : Set ℤ := {a + m * n | n : ℤ}

/-- A nonempty open set in Furstenberg's topology is infinite. -/
lemma infinite_of_nonempty_of_isOpen {U : Set ℤ} (hU : U.Nonempty)
    (hUopen : IsOpen[furstenbergTopology] U) : U.Infinite := by
  obtain ⟨a, ha⟩ := hU
  obtain ⟨m, hm, hmU⟩ := hUopen a ha
  exact Set.infinite_of_injective_forall_mem
    ((add_right_injective a).comp (mul_right_injective₀ hm)) hmU

/-- An arithmetic progression with nonzero difference is open in Furstenberg's topology. -/
lemma arithmeticProgression_isOpen (a m : ℤ) (hm : m ≠ 0) :
    IsOpen[furstenbergTopology] (arithmeticProgression a m) := by
  rintro _ ⟨k, rfl⟩
  exact ⟨m, hm, fun n ↦ ⟨k + n, by rw [mul_add, add_assoc]⟩⟩

/-- An arithmetic progression with nonzero difference is closed in Furstenberg's topology. -/
lemma arithmeticProgression_isClosed (a m : ℤ) (hm : m ≠ 0) :
    IsClosed[furstenbergTopology] (arithmeticProgression a m) := by
  rw [← @isOpen_compl_iff]
  exact fun x hx ↦ ⟨m, hm, fun n ⟨k, hk⟩ ↦
    hx ⟨k - n, by rw [mul_sub, ← add_sub_assoc, hk, add_sub_cancel_right]⟩⟩

/-- The integers other than `±1` are exactly the multiples of primes. -/
lemma compl_neg_one_one_eq_iUnion :
    ({-1, 1} : Set ℤ)ᶜ = ⋃ p : {p : ℕ | p.Prime}, arithmeticProgression 0 p := by
  ext x
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or, Set.mem_iUnion]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (n := x.natAbs) (by
      simp only [Ne, Int.natAbs_eq_iff, Nat.cast_one, h₁, h₂, or_self, not_false_eq_true])
    obtain ⟨k, rfl⟩ := Int.natCast_dvd.2 hpx
    exact ⟨⟨p, hp⟩, k, zero_add _⟩
  · rintro ⟨⟨p, hp⟩, n, rfl⟩
    constructor <;> intro h <;>
      exact hp.not_dvd_one (Int.natCast_dvd.1 (h ▸ Dvd.intro n (zero_add _).symm))

end InfinitudeOfPrimes.Furstenberg

open InfinitudeOfPrimes.Furstenberg in
theorem InfinitudeOfPrimes_Furstenberg : InfinitudeOfPrimes := by
  by_contra h
  have := (Set.not_infinite.mp h).to_subtype
  have hclosed : IsClosed[furstenbergTopology] ({-1, 1} : Set ℤ)ᶜ := by
    rw [compl_neg_one_one_eq_iUnion]
    exact @isClosed_iUnion_of_finite _ _ furstenbergTopology _ _
      fun p ↦ arithmeticProgression_isClosed 0 p (mod_cast p.property.ne_zero)
  refine infinite_of_nonempty_of_isOpen (Set.insert_nonempty _ _) ?_ (Set.toFinite {-1, 1})
  simpa only [compl_compl] using (@isOpen_compl_iff _ _ furstenbergTopology).2 hclosed
