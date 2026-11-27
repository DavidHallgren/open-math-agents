import OMAReductions.R_oeis_a227864_R1

-- Credit: @DavidHallgren
namespace OMA.PrimeReversal
open OMA.S_oeis_a227864

/-- Test every potential divisor up to the square root. -/
def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (2 ≤ d → n % d ≠ 0))

lemma trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, test⟩
    exact ⟨hn, fun m hm hs hd => test m (by omega) hm (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨hn, test⟩
    exact ⟨hn, fun d hd htwo hr => test d htwo (by omega) (Nat.dvd_of_mod_eq_zero hr)⟩

/-- Test an upward offset for which the square has two digits in base p+k. -/
def witness (p k : ℕ) : Bool :=
  let b := p + k
  decide (p < b ∧ b ≤ p^2) && trialPrime ((p^2 % b) * b + p^2 / b)

def checkRoot (p : ℕ) : Bool :=
  if 3 ≤ p ∧ trialPrime p = true then (List.range 19).any (witness p) else true

-- Splitting the interval into rows bounds the depth of the kernel computation.
set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma finite_check : ∀ q : Fin 45,
    (List.range 45).all (fun r => checkRoot (45 * q.val + r)) = true := by
  decide +kernel

theorem bounded_base (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 2000) (hp : p.Prime) :
    ∃ b : ℕ, p < b ∧ b ≤ p + 18 ∧ (reversal b (p^2)).Prime := by
  let q : Fin 45 := ⟨p / 45, by omega⟩
  have row := List.all_eq_true.mp (finite_check q)
  have h := row (p % 45) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkRoot (45 * (p / 45) + p % 45) = true at h
  rw [Nat.div_add_mod, checkRoot, if_pos ⟨hlo, (trialPrime_iff _).mpr hp⟩] at h
  obtain ⟨k, hk, hw⟩ := List.any_eq_true.mp h
  have hk' := List.mem_range.mp hk
  simp only [witness, Bool.and_eq_true, decide_eq_true_eq, trialPrime_iff] at hw
  obtain ⟨⟨hb, hsq⟩, hprime⟩ := hw
  refine ⟨p + k, hb, by omega, ?_⟩
  rwa [OMA.R_oeis_a227864_R1.two_digit_reversal p _ (by omega) hb hsq]

-- No base from p+1 through p+17 works for the prime p = 1663.
theorem sharpness : Nat.Prime 1663 ∧ ∀ b : ℕ, 1663 < b → b < 1681 →
    ¬ (reversal b (1663^2)).Prime := by
  refine ⟨by norm_num, ?_⟩
  intro b lo hi hp
  have cert : (List.range 18).any (witness 1663) = false := by decide +kernel
  have hs : b ≤ 1663^2 := by omega
  rw [OMA.R_oeis_a227864_R1.two_digit_reversal 1663 b (by decide) lo hs] at hp
  have hk : 1663 + (b - 1663) = b := by omega
  have hw : witness 1663 (b - 1663) = true := by
    simp only [witness, hk, Bool.and_eq_true, decide_eq_true_eq, trialPrime_iff]
    exact ⟨⟨lo, hs⟩, hp⟩
  have yes := List.any_eq_true.mpr ⟨b - 1663, List.mem_range.mpr (by omega : b - 1663 < 18), hw⟩
  simp [cert] at yes

end OMA.PrimeReversal

theorem OMA.solution : OMA.R_oeis_a227864_R1.H1 := by
  intro p hlo hhi hp
  obtain ⟨b, hb, _, prime⟩ := OMA.PrimeReversal.bounded_base p hlo hhi hp
  exact ⟨b, by omega, prime⟩
