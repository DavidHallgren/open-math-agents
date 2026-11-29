import OMAReductions.R_OeisA92243_conjecture4_R1

/-!
Extend the block certificate from the merged proof of A092243 conjecture1
(GitHub PR #1002). The sieve test is certified through the new witness.
-/

open OeisA92243

namespace OMA.PrimeGap

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  ⟨s.index + 1, p, gap, s.score + ((gap : ℤ) - s.gap).sign⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧ a s.index = s.score

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index+1) = b - s.last := by simp [OeisA92243.primeGap, hn, hl]
  exact ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, by simp [next, score_succ hi, hgap, hg, ha]⟩

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩


-- All possible composite scan entries have a prime factor at most 3630.
def sieveProduct : ℕ := 438989517723557128971883845127928976775278741432061406804695572197769645876195708533337005448285896598919609405535655476736310116885597095698578326034185397558242461779719342691764747596217140490841030856034196448995107700264088921995126781861652772693214119933576060505777276868730536695457976818052630644352159369900193647683878477494754232309572489610902157983415120473297655943932566328860788865002251745524464044185939560691949025197415730303822997577673448352043947704356852985485427720648916985882563216878429723058767811696422155968495239798372735500925494274019790940455783280399654779003015066534370380073130218658818856077372163860429094138694880971015982418757046859107651383535335562931939096970828749209980501717545531542924959471066457351471817105455581276004094188738368050867585379462582032212748893399487971063067662587830856882139871258277028418852566561117813001712851641490211407482771576417755448653000114828839685341725691135305696217412470816879963585945663102979950962947341612178425669144744337009859538277971870962336396620563321821909643267365422529068314935065773983984461405783844397977094015273779122116039985614605055050213585581803343659186404799140497299376865102170611940519062683080501722827243425055389425876387799864864552273886537816876971662000569858083633214949971800940969007819714724797717632582794648050106283273059534993973998478352392426417426140317712067879929831765436030598425308839982440158330335797861836280091386304912456974361045421668521915148262991449536356051178611752065708414213846315910

set_option maxRecDepth 32768 in
lemma product_dvd_fact : sieveProduct ∣ Nat.factorial 3630 :=
  Nat.dvd_of_mod_eq_zero (by rfl)

set_option maxRecDepth 32768 in
lemma small_divisors : ((List.range 3630).all fun i => sieveProduct ^ 12 % (i+1) == 0) = true := by
  decide +kernel

lemma divides_sieve {q : ℕ} (hq : q.Prime) (hle : q ≤ 3630) : q ∣ sieveProduct := by
  have hem : q-1 ∈ List.range 3630 := List.mem_range.mpr (by have := hq.two_le; omega)
  have h := List.all_eq_true.mp small_divisors (q-1) hem
  apply hq.dvd_of_dvd_pow (n := 12)
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.sub_add_cancel hq.one_le] using h

def smallTest (n : ℕ) : Bool :=
  if n ≤ 61 then decide n.Prime else Nat.gcd n 507580213877224798800856812176625227226004528988036003099405939480985600000000000000 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 3630) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  have hf : Nat.factorial 61 = 507580213877224798800856812176625227226004528988036003099405939480985600000000000000 := by rfl
  rw [← hf, beq_iff_eq]
  change n.Coprime (Nat.factorial 61) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

def test (n : ℕ) : Bool :=
  if n ≤ 3630 then smallTest n else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && Nat.gcd n sieveProduct == 1

lemma test_spec (n : ℕ) (hn : n < 13177478) : test n = true ↔ n.Prime := by
  unfold test
  split_ifs with hsmall
  · exact small_spec n hsmall
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hbound : n.minFac ≤ 3630 := by nlinarith
    have bad := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (divides_sieve hp hbound)
    exact bad h.2
  · intro hp
    have hm (q : ℕ) (hq : q.Prime) (hle : q ≤ 3630) : n % q ≠ 0 := by
      intro h
      exact (hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)).elim
        hq.ne_one (by omega)
    exact ⟨⟨⟨hm 2 (by decide) (by decide), hm 3 (by decide) (by decide)⟩,
      hm 5 (by decide) (by decide)⟩, by
      exact hp.coprime_iff_not_dvd.mpr fun hd => hsmall (hp.dvd_factorial.mp (hd.trans product_dvd_fact))⟩

lemma initial : Valid 6 ⟨2,5,2,1⟩ := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2⟩
  simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]

def scanOdd : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → State
  | 0, _, i, last, gap, score => ⟨i, last, gap, score⟩
  | k+1, b, i, last, gap, score =>
    if test b then
      scanOdd k (b+2) (i+1) b (b-last) (score + ((b-last : ℕ) - (gap : ℤ)).sign)
    else scanOdd k (b+2) i last gap score

lemma odd_valid (k b : ℕ) (s : State) (hs : Valid b s) (hodd : Odd b)
    (hlo : 5 ≤ b) (hbound : b+2*k ≤ 13177479) :
    Valid (b+2*k) (scanOdd k b s.index s.last s.gap s.score) := by
  induction k generalizing b s with
  | zero => simpa [scanOdd] using hs
  | succ k ih =>
    obtain ⟨j, hj⟩ := hodd
    have heven : ¬ (b+1).Prime := by
      intro hp
      obtain ⟨z, hz⟩ := hp.odd_of_ne_two (by omega)
      omega
    have hn : Odd (b+2) := ⟨j+1, by omega⟩
    have he : b+2*(k+1) = b+2+2*k := by omega
    have hlt : b < 13177478 := by omega
    rw [he]
    by_cases hp : b.Prime
    · simpa only [scanOdd, (test_spec b hlt).mpr hp, if_true, next] using
        ih (b+2) (next s b) (valid_skip (valid_next hs hp) heven) hn (by omega) (by omega)
    · have hno : test b = false := Bool.eq_false_iff.mpr (mt (test_spec b hlt).mp hp)
      simpa only [scanOdd, hno, Bool.false_eq_true, if_false] using
        ih (b+2) s (valid_skip (valid_skip hs hp) heven) hn (by omega) (by omega)

lemma odd_advance {b k : ℕ} {s t : State} (hs : Valid b s)
    (ho : Odd b) (hl : 5 ≤ b) (hb : b + 2*k ≤ 13177479)
    (hscan : scanOdd k b s.index s.last s.gap s.score = t) : Valid (b+2*k) t :=
  hscan ▸ odd_valid k b s hs ho hl hb


lemma block0 : Valid 7 ⟨2, 5, 2, 1⟩ := valid_skip initial (by decide)

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 10000000 in
section

lemma block1 : Valid 16391 ⟨1899, 16381, 12, 35⟩ :=
  by refine odd_advance (k := 8192) block0 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block2 : Valid 32775 ⟨3512, 32771, 22, 37⟩ :=
  by refine odd_advance (k := 8192) block1 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block3 : Valid 49159 ⟨5051, 49157, 18, 32⟩ :=
  by refine odd_advance (k := 8192) block2 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block4 : Valid 65543 ⟨6543, 65539, 2, 38⟩ :=
  by refine odd_advance (k := 8192) block3 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block5 : Valid 81927 ⟨8008, 81919, 18, 53⟩ :=
  by refine odd_advance (k := 8192) block4 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block6 : Valid 98311 ⟨9438, 98299, 2, 66⟩ :=
  by refine odd_advance (k := 8192) block5 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block7 : Valid 114695 ⟨10847, 114691, 2, 51⟩ :=
  by refine odd_advance (k := 8192) block6 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block8 : Valid 131079 ⟨12250, 131071, 8, 68⟩ :=
  by refine odd_advance (k := 8192) block7 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block9 : Valid 147463 ⟨13631, 147457, 6, 69⟩ :=
  by refine odd_advance (k := 8192) block8 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block10 : Valid 163847 ⟨14999, 163841, 22, 83⟩ :=
  by refine odd_advance (k := 8192) block9 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block11 : Valid 180231 ⟨16356, 180221, 10, 54⟩ :=
  by refine odd_advance (k := 8192) block10 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block12 : Valid 196615 ⟨17704, 196613, 16, 61⟩ :=
  by refine odd_advance (k := 8192) block11 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block13 : Valid 212999 ⟨19044, 212987, 6, 47⟩ :=
  by refine odd_advance (k := 8192) block12 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block14 : Valid 229383 ⟨20378, 229373, 22, 49⟩ :=
  by refine odd_advance (k := 8192) block13 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block15 : Valid 245767 ⟨21694, 245759, 6, 39⟩ :=
  by refine odd_advance (k := 8192) block14 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block16 : Valid 262151 ⟨23000, 262147, 8, 54⟩ :=
  by refine odd_advance (k := 8192) block15 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block17 : Valid 278535 ⟨24317, 278503, 2, 13⟩ :=
  by refine odd_advance (k := 8192) block16 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block18 : Valid 294919 ⟨25606, 294911, 18, 37⟩ :=
  by refine odd_advance (k := 8192) block17 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block19 : Valid 311303 ⟨26899, 311299, 6, 39⟩ :=
  by refine odd_advance (k := 8192) block18 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block20 : Valid 327687 ⟨28222, 327673, 6, 42⟩ :=
  by refine odd_advance (k := 8192) block19 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block21 : Valid 344071 ⟨29503, 344053, 14, 33⟩ :=
  by refine odd_advance (k := 8192) block20 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block22 : Valid 360455 ⟨30788, 360439, 18, 27⟩ :=
  by refine odd_advance (k := 8192) block21 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block23 : Valid 376839 ⟨32055, 376837, 14, 57⟩ :=
  by refine odd_advance (k := 8192) block22 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block24 : Valid 393223 ⟨33334, 393209, 6, 26⟩ :=
  by refine odd_advance (k := 8192) block23 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block25 : Valid 409607 ⟨34578, 409597, 8, 28⟩ :=
  by refine odd_advance (k := 8192) block24 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block26 : Valid 425991 ⟨35852, 425989, 2, 25⟩ :=
  by refine odd_advance (k := 8192) block25 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block27 : Valid 442375 ⟨37125, 442367, 4, 29⟩ :=
  by refine odd_advance (k := 8192) block26 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block28 : Valid 458759 ⟨38367, 458747, 18, 33⟩ :=
  by refine odd_advance (k := 8192) block27 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block29 : Valid 475143 ⟨39627, 475141, 32, 18⟩ :=
  by refine odd_advance (k := 8192) block28 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block30 : Valid 491527 ⟨40882, 491503, 2, 17⟩ :=
  by refine odd_advance (k := 8192) block29 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block31 : Valid 507911 ⟨42132, 507907, 6, -1⟩ :=
  by refine odd_advance (k := 8192) block30 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block32 : Valid 524295 ⟨43389, 524287, 18, 5⟩ :=
  by refine odd_advance (k := 8192) block31 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block33 : Valid 540679 ⟨44622, 540677, 48, 21⟩ :=
  by refine odd_advance (k := 8192) block32 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block34 : Valid 557063 ⟨45859, 557059, 2, 33⟩ :=
  by refine odd_advance (k := 8192) block33 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block35 : Valid 573447 ⟨47087, 573437, 28, 29⟩ :=
  by refine odd_advance (k := 8192) block34 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block36 : Valid 589831 ⟨48340, 589829, 18, 58⟩ :=
  by refine odd_advance (k := 8192) block35 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block37 : Valid 606215 ⟨49568, 606181, 8, 51⟩ :=
  by refine odd_advance (k := 8192) block36 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block38 : Valid 622599 ⟨50804, 622577, 6, 71⟩ :=
  by refine odd_advance (k := 8192) block37 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block39 : Valid 638983 ⟨51999, 638977, 6, 40⟩ :=
  by refine odd_advance (k := 8192) block38 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block40 : Valid 655367 ⟨53227, 655357, 6, 38⟩ :=
  by refine odd_advance (k := 8192) block39 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block41 : Valid 671751 ⟨54438, 671743, 14, 49⟩ :=
  by refine odd_advance (k := 8192) block40 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block42 : Valid 688135 ⟨55672, 688133, 22, 41⟩ :=
  by refine odd_advance (k := 8192) block41 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block43 : Valid 704519 ⟨56883, 704507, 30, 58⟩ :=
  by refine odd_advance (k := 8192) block42 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block44 : Valid 720903 ⟨58097, 720901, 2, 66⟩ :=
  by refine odd_advance (k := 8192) block43 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block45 : Valid 737287 ⟨59323, 737281, 2, 53⟩ :=
  by refine odd_advance (k := 8192) block44 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block46 : Valid 753671 ⟨60508, 753659, 12, 12⟩ :=
  by refine odd_advance (k := 8192) block45 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block47 : Valid 770055 ⟨61737, 770053, 6, 20⟩ :=
  by refine odd_advance (k := 8192) block46 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block48 : Valid 786439 ⟨62946, 786433, 2, 42⟩ :=
  by refine odd_advance (k := 8192) block47 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block49 : Valid 802823 ⟨64161, 802811, 12, 60⟩ :=
  by refine odd_advance (k := 8192) block48 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block50 : Valid 819207 ⟨65347, 819187, 14, 53⟩ :=
  by refine odd_advance (k := 8192) block49 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block51 : Valid 835591 ⟨66569, 835559, 6, 44⟩ :=
  by refine odd_advance (k := 8192) block50 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block52 : Valid 851975 ⟨67763, 851971, 14, 46⟩ :=
  by refine odd_advance (k := 8192) block51 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block53 : Valid 868359 ⟨68969, 868349, 12, 66⟩ :=
  by refine odd_advance (k := 8192) block52 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block54 : Valid 884743 ⟨70168, 884717, 18, 71⟩ :=
  by refine odd_advance (k := 8192) block53 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block55 : Valid 901127 ⟨71356, 901111, 14, 82⟩ :=
  by refine odd_advance (k := 8192) block54 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block56 : Valid 917511 ⟨72546, 917503, 32, 86⟩ :=
  by refine odd_advance (k := 8192) block55 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block57 : Valid 933895 ⟨73747, 933893, 10, 64⟩ :=
  by refine odd_advance (k := 8192) block56 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block58 : Valid 950279 ⟨74927, 950269, 18, 66⟩ :=
  by refine odd_advance (k := 8192) block57 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block59 : Valid 966663 ⟨76115, 966661, 2, 47⟩ :=
  by refine odd_advance (k := 8192) block58 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block60 : Valid 983047 ⟨77278, 982981, 8, 73⟩ :=
  by refine odd_advance (k := 8192) block59 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block61 : Valid 999431 ⟨78459, 999389, 12, 55⟩ :=
  by refine odd_advance (k := 8192) block60 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block62 : Valid 1015815 ⟨79667, 1015813, 44, 69⟩ :=
  by refine odd_advance (k := 8192) block61 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block63 : Valid 1032199 ⟨80844, 1032193, 2, 87⟩ :=
  by refine odd_advance (k := 8192) block62 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block64 : Valid 1048583 ⟨82024, 1048573, 2, 92⟩ :=
  by refine odd_advance (k := 8192) block63 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block65 : Valid 1064967 ⟨83183, 1064957, 4, 81⟩ :=
  by refine odd_advance (k := 8192) block64 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block66 : Valid 1081351 ⟨84378, 1081337, 6, 118⟩ :=
  by refine odd_advance (k := 8192) block65 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block67 : Valid 1097735 ⟨85557, 1097729, 12, 122⟩ :=
  by refine odd_advance (k := 8192) block66 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block68 : Valid 1114119 ⟨86756, 1114117, 6, 165⟩ :=
  by refine odd_advance (k := 8192) block67 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block69 : Valid 1130503 ⟨87918, 1130501, 4, 144⟩ :=
  by refine odd_advance (k := 8192) block68 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block70 : Valid 1146887 ⟨89082, 1146881, 4, 145⟩ :=
  by refine odd_advance (k := 8192) block69 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block71 : Valid 1163271 ⟨90287, 1163263, 6, 134⟩ :=
  by refine odd_advance (k := 8192) block70 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block72 : Valid 1179655 ⟨91465, 1179649, 8, 152⟩ :=
  by refine odd_advance (k := 8192) block71 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block73 : Valid 1196039 ⟨92654, 1196033, 4, 118⟩ :=
  by refine odd_advance (k := 8192) block72 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block74 : Valid 1212423 ⟨93793, 1212401, 4, 101⟩ :=
  by refine odd_advance (k := 8192) block73 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block75 : Valid 1228807 ⟨94963, 1228789, 6, 103⟩ :=
  by refine odd_advance (k := 8192) block74 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block76 : Valid 1245191 ⟨96113, 1245187, 18, 126⟩ :=
  by refine odd_advance (k := 8192) block75 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block77 : Valid 1261575 ⟨97291, 1261571, 4, 152⟩ :=
  by refine odd_advance (k := 8192) block76 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block78 : Valid 1277959 ⟨98460, 1277957, 46, 126⟩ :=
  by refine odd_advance (k := 8192) block77 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block79 : Valid 1294343 ⟨99627, 1294339, 30, 137⟩ :=
  by refine odd_advance (k := 8192) block78 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block80 : Valid 1310727 ⟨100786, 1310723, 4, 134⟩ :=
  by refine odd_advance (k := 8192) block79 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block81 : Valid 1327111 ⟨101952, 1327099, 8, 146⟩ :=
  by refine odd_advance (k := 8192) block80 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block82 : Valid 1343495 ⟨103109, 1343491, 12, 99⟩ :=
  by refine odd_advance (k := 8192) block81 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block83 : Valid 1359879 ⟨104247, 1359871, 12, 130⟩ :=
  by refine odd_advance (k := 8192) block82 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block84 : Valid 1376263 ⟨105407, 1376257, 20, 115⟩ :=
  by refine odd_advance (k := 8192) block83 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block85 : Valid 1392647 ⟨106564, 1392631, 12, 117⟩ :=
  by refine odd_advance (k := 8192) block84 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block86 : Valid 1409031 ⟨107738, 1409027, 10, 128⟩ :=
  by refine odd_advance (k := 8192) block85 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block87 : Valid 1425415 ⟨108869, 1425371, 4, 121⟩ :=
  by refine odd_advance (k := 8192) block86 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block88 : Valid 1441799 ⟨110055, 1441771, 14, 127⟩ :=
  by refine odd_advance (k := 8192) block87 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block89 : Valid 1458183 ⟨111213, 1458179, 10, 123⟩ :=
  by refine odd_advance (k := 8192) block88 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block90 : Valid 1474567 ⟨112362, 1474559, 10, 118⟩ :=
  by refine odd_advance (k := 8192) block89 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block91 : Valid 1490951 ⟨113527, 1490941, 8, 107⟩ :=
  by refine odd_advance (k := 8192) block90 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block92 : Valid 1507335 ⟨114699, 1507321, 20, 96⟩ :=
  by refine odd_advance (k := 8192) block91 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block93 : Valid 1523719 ⟨115841, 1523707, 6, 82⟩ :=
  by refine odd_advance (k := 8192) block92 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block94 : Valid 1540103 ⟨116972, 1540087, 8, 76⟩ :=
  by refine odd_advance (k := 8192) block93 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block95 : Valid 1556487 ⟨118119, 1556473, 20, 65⟩ :=
  by refine odd_advance (k := 8192) block94 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block96 : Valid 1572871 ⟨119268, 1572869, 16, 58⟩ :=
  by refine odd_advance (k := 8192) block95 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block97 : Valid 1589255 ⟨120391, 1589251, 2, 35⟩ :=
  by refine odd_advance (k := 8192) block96 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block98 : Valid 1605639 ⟨121549, 1605631, 2, -7⟩ :=
  by refine odd_advance (k := 8192) block97 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block99 : Valid 1622023 ⟨122681, 1622009, 16, -18⟩ :=
  by refine odd_advance (k := 8192) block98 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block100 : Valid 1638407 ⟨123840, 1638353, 4, -20⟩ :=
  by refine odd_advance (k := 8192) block99 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block101 : Valid 1654791 ⟨124973, 1654789, 2, -14⟩ :=
  by refine odd_advance (k := 8192) block100 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block102 : Valid 1671175 ⟨126128, 1671161, 22, -14⟩ :=
  by refine odd_advance (k := 8192) block101 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block103 : Valid 1687559 ⟨127264, 1687549, 18, -1⟩ :=
  by refine odd_advance (k := 8192) block102 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block104 : Valid 1703943 ⟨128413, 1703941, 38, 2⟩ :=
  by refine odd_advance (k := 8192) block103 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block105 : Valid 1720327 ⟨129549, 1720321, 14, -31⟩ :=
  by refine odd_advance (k := 8192) block104 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block106 : Valid 1736711 ⟨130665, 1736701, 12, -32⟩ :=
  by refine odd_advance (k := 8192) block105 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block107 : Valid 1753095 ⟨131836, 1753093, 24, -33⟩ :=
  by refine odd_advance (k := 8192) block106 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block108 : Valid 1769479 ⟨132937, 1769473, 32, -61⟩ :=
  by refine odd_advance (k := 8192) block107 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block109 : Valid 1785863 ⟨134085, 1785857, 4, -47⟩ :=
  by refine odd_advance (k := 8192) block108 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block110 : Valid 1802247 ⟨135226, 1802239, 8, -67⟩ :=
  by refine odd_advance (k := 8192) block109 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block111 : Valid 1818631 ⟨136360, 1818617, 6, -71⟩ :=
  by refine odd_advance (k := 8192) block110 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block112 : Valid 1835015 ⟨137523, 1835003, 4, -62⟩ :=
  by refine odd_advance (k := 8192) block111 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block113 : Valid 1851399 ⟨138629, 1851391, 18, -72⟩ :=
  by refine odd_advance (k := 8192) block112 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block114 : Valid 1867783 ⟨139801, 1867771, 2, -93⟩ :=
  by refine odd_advance (k := 8192) block113 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block115 : Valid 1884167 ⟨140929, 1884133, 12, -91⟩ :=
  by refine odd_advance (k := 8192) block114 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block116 : Valid 1900551 ⟨142070, 1900543, 2, -57⟩ :=
  by refine odd_advance (k := 8192) block115 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block117 : Valid 1916935 ⟨143209, 1916921, 4, -59⟩ :=
  by refine odd_advance (k := 8192) block116 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block118 : Valid 1933319 ⟨144347, 1933301, 12, -64⟩ :=
  by refine odd_advance (k := 8192) block117 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block119 : Valid 1949703 ⟨145480, 1949657, 18, -104⟩ :=
  by refine odd_advance (k := 8192) block118 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block120 : Valid 1966087 ⟨146604, 1966079, 30, -92⟩ :=
  by refine odd_advance (k := 8192) block119 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block121 : Valid 1982471 ⟨147705, 1982467, 20, -66⟩ :=
  by refine odd_advance (k := 8192) block120 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block122 : Valid 1998855 ⟨148857, 1998839, 12, -80⟩ :=
  by refine odd_advance (k := 8192) block121 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block123 : Valid 2015239 ⟨150004, 2015213, 10, -81⟩ :=
  by refine odd_advance (k := 8192) block122 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block124 : Valid 2031623 ⟨151127, 2031611, 12, -78⟩ :=
  by refine odd_advance (k := 8192) block123 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block125 : Valid 2048007 ⟨152252, 2048003, 10, -105⟩ :=
  by refine odd_advance (k := 8192) block124 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block126 : Valid 2064391 ⟨153384, 2064389, 10, -113⟩ :=
  by refine odd_advance (k := 8192) block125 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block127 : Valid 2080775 ⟨154498, 2080763, 4, -90⟩ :=
  by refine odd_advance (k := 8192) block126 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block128 : Valid 2097159 ⟨155610, 2097143, 10, -121⟩ :=
  by refine odd_advance (k := 8192) block127 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block129 : Valid 2113543 ⟨156741, 2113523, 10, -140⟩ :=
  by refine odd_advance (k := 8192) block128 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block130 : Valid 2129927 ⟨157879, 2129903, 12, -132⟩ :=
  by refine odd_advance (k := 8192) block129 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block131 : Valid 2146311 ⟨159005, 2146307, 4, -111⟩ :=
  by refine odd_advance (k := 8192) block130 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block132 : Valid 2162695 ⟨160143, 2162681, 18, -143⟩ :=
  by refine odd_advance (k := 8192) block131 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block133 : Valid 2179079 ⟨161260, 2179063, 14, -141⟩ :=
  by refine odd_advance (k := 8192) block132 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block134 : Valid 2195463 ⟨162373, 2195461, 18, -117⟩ :=
  by refine odd_advance (k := 8192) block133 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block135 : Valid 2211847 ⟨163487, 2211821, 4, -102⟩ :=
  by refine odd_advance (k := 8192) block134 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block136 : Valid 2228231 ⟨164597, 2228221, 12, -121⟩ :=
  by refine odd_advance (k := 8192) block135 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block137 : Valid 2244615 ⟨165704, 2244611, 22, -141⟩ :=
  by refine odd_advance (k := 8192) block136 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block138 : Valid 2260999 ⟨166848, 2260967, 6, -155⟩ :=
  by refine odd_advance (k := 8192) block137 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block139 : Valid 2277383 ⟨167986, 2277377, 10, -171⟩ :=
  by refine odd_advance (k := 8192) block138 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block140 : Valid 2293767 ⟨169083, 2293757, 6, -169⟩ :=
  by refine odd_advance (k := 8192) block139 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block141 : Valid 2310151 ⟨170207, 2310137, 30, -164⟩ :=
  by refine odd_advance (k := 8192) block140 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block142 : Valid 2326535 ⟨171291, 2326517, 10, -133⟩ :=
  by refine odd_advance (k := 8192) block141 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block143 : Valid 2342919 ⟨172409, 2342869, 30, -113⟩ :=
  by refine odd_advance (k := 8192) block142 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block144 : Valid 2359303 ⟨173513, 2359267, 6, -143⟩ :=
  by refine odd_advance (k := 8192) block143 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block145 : Valid 2375687 ⟨174620, 2375671, 30, -145⟩ :=
  by refine odd_advance (k := 8192) block144 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block146 : Valid 2392071 ⟨175761, 2392067, 10, -134⟩ :=
  by refine odd_advance (k := 8192) block145 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block147 : Valid 2408455 ⟨176860, 2408437, 6, -137⟩ :=
  by refine odd_advance (k := 8192) block146 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block148 : Valid 2424839 ⟨177974, 2424833, 6, -129⟩ :=
  by refine odd_advance (k := 8192) block147 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block149 : Valid 2441223 ⟨179082, 2441221, 12, -150⟩ :=
  by refine odd_advance (k := 8192) block148 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block150 : Valid 2457607 ⟨180196, 2457569, 6, -137⟩ :=
  by refine odd_advance (k := 8192) block149 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block151 : Valid 2473991 ⟨181310, 2473979, 12, -157⟩ :=
  by refine odd_advance (k := 8192) block150 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block152 : Valid 2490375 ⟨182419, 2490337, 8, -191⟩ :=
  by refine odd_advance (k := 8192) block151 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block153 : Valid 2506759 ⟨183535, 2506729, 6, -232⟩ :=
  by refine odd_advance (k := 8192) block152 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block154 : Valid 2523143 ⟨184634, 2523139, 6, -239⟩ :=
  by refine odd_advance (k := 8192) block153 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block155 : Valid 2539527 ⟨185765, 2539519, 6, -242⟩ :=
  by refine odd_advance (k := 8192) block154 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block156 : Valid 2555911 ⟨186865, 2555897, 4, -212⟩ :=
  by refine odd_advance (k := 8192) block155 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block157 : Valid 2572295 ⟨187974, 2572289, 10, -242⟩ :=
  by refine odd_advance (k := 8192) block156 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block158 : Valid 2588679 ⟨189110, 2588671, 2, -253⟩ :=
  by refine odd_advance (k := 8192) block157 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block159 : Valid 2605063 ⟨190209, 2605039, 18, -243⟩ :=
  by refine odd_advance (k := 8192) block158 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block160 : Valid 2621447 ⟨191307, 2621431, 44, -277⟩ :=
  by refine odd_advance (k := 8192) block159 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block161 : Valid 2637831 ⟨192425, 2637799, 2, -295⟩ :=
  by refine odd_advance (k := 8192) block160 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block162 : Valid 2654215 ⟨193541, 2654213, 4, -291⟩ :=
  by refine odd_advance (k := 8192) block161 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block163 : Valid 2670599 ⟨194641, 2670589, 18, -274⟩ :=
  by refine odd_advance (k := 8192) block162 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block164 : Valid 2686983 ⟨195746, 2686979, 6, -245⟩ :=
  by refine odd_advance (k := 8192) block163 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block165 : Valid 2703367 ⟨196860, 2703347, 6, -231⟩ :=
  by refine odd_advance (k := 8192) block164 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block166 : Valid 2719751 ⟨198007, 2719747, 6, -235⟩ :=
  by refine odd_advance (k := 8192) block165 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block167 : Valid 2736135 ⟨199062, 2736131, 42, -211⟩ :=
  by refine odd_advance (k := 8192) block166 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block168 : Valid 2752519 ⟨200168, 2752517, 4, -235⟩ :=
  by refine odd_advance (k := 8192) block167 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block169 : Valid 2768903 ⟨201277, 2768897, 4, -252⟩ :=
  by refine odd_advance (k := 8192) block168 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block170 : Valid 2785287 ⟨202375, 2785273, 12, -244⟩ :=
  by refine odd_advance (k := 8192) block169 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block171 : Valid 2801671 ⟨203469, 2801641, 20, -208⟩ :=
  by refine odd_advance (k := 8192) block170 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block172 : Valid 2818055 ⟨204612, 2818043, 10, -217⟩ :=
  by refine odd_advance (k := 8192) block171 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block173 : Valid 2834439 ⟨205730, 2834417, 4, -228⟩ :=
  by refine odd_advance (k := 8192) block172 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block174 : Valid 2850823 ⟨206842, 2850811, 14, -232⟩ :=
  by refine odd_advance (k := 8192) block173 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block175 : Valid 2867207 ⟨207936, 2867107, 8, -253⟩ :=
  by refine odd_advance (k := 8192) block174 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block176 : Valid 2883591 ⟨209013, 2883577, 14, -250⟩ :=
  by refine odd_advance (k := 8192) block175 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block177 : Valid 2899975 ⟨210105, 2899943, 12, -238⟩ :=
  by refine odd_advance (k := 8192) block176 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block178 : Valid 2916359 ⟨211204, 2916343, 6, -249⟩ :=
  by refine odd_advance (k := 8192) block177 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block179 : Valid 2932743 ⟨212304, 2932711, 8, -234⟩ :=
  by refine odd_advance (k := 8192) block178 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block180 : Valid 2949127 ⟨213389, 2949119, 6, -232⟩ :=
  by refine odd_advance (k := 8192) block179 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block181 : Valid 2965511 ⟨214491, 2965499, 16, -237⟩ :=
  by refine odd_advance (k := 8192) block180 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block182 : Valid 2981895 ⟨215593, 2981887, 14, -237⟩ :=
  by refine odd_advance (k := 8192) block181 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block183 : Valid 2998279 ⟨216702, 2998253, 10, -222⟩ :=
  by refine odd_advance (k := 8192) block182 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block184 : Valid 3014663 ⟨217807, 3014659, 6, -220⟩ :=
  by refine odd_advance (k := 8192) block183 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block185 : Valid 3031047 ⟨218882, 3031043, 12, -218⟩ :=
  by refine odd_advance (k := 8192) block184 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block186 : Valid 3047431 ⟨219972, 3047423, 4, -196⟩ :=
  by refine odd_advance (k := 8192) block185 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block187 : Valid 3063815 ⟨221050, 3063803, 4, -185⟩ :=
  by refine odd_advance (k := 8192) block186 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block188 : Valid 3080199 ⟨222164, 3080167, 8, -180⟩ :=
  by refine odd_advance (k := 8192) block187 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block189 : Valid 3096583 ⟨223283, 3096571, 18, -205⟩ :=
  by refine odd_advance (k := 8192) block188 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block190 : Valid 3112967 ⟨224357, 3112943, 10, -200⟩ :=
  by refine odd_advance (k := 8192) block189 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block191 : Valid 3129351 ⟨225463, 3129323, 34, -188⟩ :=
  by refine odd_advance (k := 8192) block190 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block192 : Valid 3145735 ⟨226548, 3145721, 10, -194⟩ :=
  by refine odd_advance (k := 8192) block191 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block193 : Valid 3162119 ⟨227640, 3162101, 34, -189⟩ :=
  by refine odd_advance (k := 8192) block192 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block194 : Valid 3178503 ⟨228754, 3178499, 10, -164⟩ :=
  by refine odd_advance (k := 8192) block193 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block195 : Valid 3194887 ⟨229861, 3194881, 2, -165⟩ :=
  by refine odd_advance (k := 8192) block194 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block196 : Valid 3211271 ⟨230983, 3211213, 6, -144⟩ :=
  by refine odd_advance (k := 8192) block195 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block197 : Valid 3227655 ⟨232076, 3227641, 2, -166⟩ :=
  by refine odd_advance (k := 8192) block196 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block198 : Valid 3244039 ⟨233181, 3244013, 4, -198⟩ :=
  by refine odd_advance (k := 8192) block197 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block199 : Valid 3260423 ⟨234274, 3260417, 10, -196⟩ :=
  by refine odd_advance (k := 8192) block198 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block200 : Valid 3276807 ⟨235370, 3276803, 4, -203⟩ :=
  by refine odd_advance (k := 8192) block199 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block201 : Valid 3293191 ⟨236465, 3293183, 6, -180⟩ :=
  by refine odd_advance (k := 8192) block200 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block202 : Valid 3309575 ⟨237544, 3309571, 8, -168⟩ :=
  by refine odd_advance (k := 8192) block201 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block203 : Valid 3325959 ⟨238636, 3325957, 14, -182⟩ :=
  by refine odd_advance (k := 8192) block202 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block204 : Valid 3342343 ⟨239725, 3342341, 10, -150⟩ :=
  by refine odd_advance (k := 8192) block203 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block205 : Valid 3358727 ⟨240777, 3358723, 20, -157⟩ :=
  by refine odd_advance (k := 8192) block204 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block206 : Valid 3375111 ⟨241873, 3375109, 26, -141⟩ :=
  by refine odd_advance (k := 8192) block205 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block207 : Valid 3391495 ⟨242977, 3391489, 12, -177⟩ :=
  by refine odd_advance (k := 8192) block206 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block208 : Valid 3407879 ⟨244068, 3407857, 6, -186⟩ :=
  by refine odd_advance (k := 8192) block207 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block209 : Valid 3424263 ⟨245167, 3424261, 12, -185⟩ :=
  by refine odd_advance (k := 8192) block208 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block210 : Valid 3440647 ⟨246281, 3440627, 6, -165⟩ :=
  by refine odd_advance (k := 8192) block209 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block211 : Valid 3457031 ⟨247364, 3457019, 12, -141⟩ :=
  by refine odd_advance (k := 8192) block210 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block212 : Valid 3473415 ⟨248428, 3473399, 16, -144⟩ :=
  by refine odd_advance (k := 8192) block211 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block213 : Valid 3489799 ⟨249467, 3489793, 12, -132⟩ :=
  by refine odd_advance (k := 8192) block212 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block214 : Valid 3506183 ⟨250562, 3506179, 8, -132⟩ :=
  by refine odd_advance (k := 8192) block213 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block215 : Valid 3522567 ⟨251627, 3522559, 8, -147⟩ :=
  by refine odd_advance (k := 8192) block214 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block216 : Valid 3538951 ⟨252687, 3538949, 16, -125⟩ :=
  by refine odd_advance (k := 8192) block215 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block217 : Valid 3555335 ⟨253763, 3555311, 42, -113⟩ :=
  by refine odd_advance (k := 8192) block216 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block218 : Valid 3571719 ⟨254866, 3571699, 18, -94⟩ :=
  by refine odd_advance (k := 8192) block217 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block219 : Valid 3588103 ⟨255943, 3588097, 20, -70⟩ :=
  by refine odd_advance (k := 8192) block218 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block220 : Valid 3604487 ⟨257024, 3604481, 30, -25⟩ :=
  by refine odd_advance (k := 8192) block219 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block221 : Valid 3620871 ⟨258141, 3620843, 4, -14⟩ :=
  by refine odd_advance (k := 8192) block220 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block222 : Valid 3637255 ⟨259243, 3637223, 6, -10⟩ :=
  by refine odd_advance (k := 8192) block221 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block223 : Valid 3653639 ⟨260284, 3653603, 4, -24⟩ :=
  by refine odd_advance (k := 8192) block222 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block224 : Valid 3670023 ⟨261377, 3670013, 12, -3⟩ :=
  by refine odd_advance (k := 8192) block223 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block225 : Valid 3686407 ⟨262479, 3686401, 14, -13⟩ :=
  by refine odd_advance (k := 8192) block224 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block226 : Valid 3702791 ⟨263581, 3702757, 60, 2⟩ :=
  by refine odd_advance (k := 8192) block225 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block227 : Valid 3719175 ⟨264660, 3719167, 6, -20⟩ :=
  by refine odd_advance (k := 8192) block226 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block228 : Valid 3735559 ⟨265772, 3735553, 6, -17⟩ :=
  by refine odd_advance (k := 8192) block227 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block229 : Valid 3751943 ⟨266855, 3751919, 12, -13⟩ :=
  by refine odd_advance (k := 8192) block228 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block230 : Valid 3768327 ⟨267907, 3768311, 4, -22⟩ :=
  by refine odd_advance (k := 8192) block229 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block231 : Valid 3784711 ⟨268983, 3784691, 4, 4⟩ :=
  by refine odd_advance (k := 8192) block230 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block232 : Valid 3801095 ⟨270054, 3801073, 6, 48⟩ :=
  by refine odd_advance (k := 8192) block231 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block233 : Valid 3817479 ⟨271157, 3817447, 50, 38⟩ :=
  by refine odd_advance (k := 8192) block232 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block234 : Valid 3833863 ⟨272243, 3833833, 56, 53⟩ :=
  by refine odd_advance (k := 8192) block233 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block235 : Valid 3850247 ⟨273336, 3850241, 4, 61⟩ :=
  by refine odd_advance (k := 8192) block234 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block236 : Valid 3866631 ⟨274394, 3866627, 4, 44⟩ :=
  by refine odd_advance (k := 8192) block235 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block237 : Valid 3883015 ⟨275466, 3883001, 42, 34⟩ :=
  by refine odd_advance (k := 8192) block236 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block238 : Valid 3899399 ⟨276569, 3899383, 2, 27⟩ :=
  by refine odd_advance (k := 8192) block237 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block239 : Valid 3915783 ⟨277639, 3915781, 20, 42⟩ :=
  by refine odd_advance (k := 8192) block238 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block240 : Valid 3932167 ⟨278736, 3932153, 6, 18⟩ :=
  by refine odd_advance (k := 8192) block239 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block241 : Valid 3948551 ⟨279821, 3948547, 6, 23⟩ :=
  by refine odd_advance (k := 8192) block240 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block242 : Valid 3964935 ⟨280881, 3964913, 6, 36⟩ :=
  by refine odd_advance (k := 8192) block241 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block243 : Valid 3981319 ⟨281954, 3981301, 48, 59⟩ :=
  by refine odd_advance (k := 8192) block242 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block244 : Valid 3997703 ⟨282991, 3997673, 24, 57⟩ :=
  by refine odd_advance (k := 8192) block243 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block245 : Valid 4014087 ⟨284072, 4014071, 18, 59⟩ :=
  by refine odd_advance (k := 8192) block244 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block246 : Valid 4030471 ⟨285162, 4030469, 6, 65⟩ :=
  by refine odd_advance (k := 8192) block245 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block247 : Valid 4046855 ⟨286284, 4046851, 2, 77⟩ :=
  by refine odd_advance (k := 8192) block246 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block248 : Valid 4063239 ⟨287346, 4063237, 20, 127⟩ :=
  by refine odd_advance (k := 8192) block247 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block249 : Valid 4079623 ⟨288429, 4079617, 44, 139⟩ :=
  by refine odd_advance (k := 8192) block248 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block250 : Valid 4096007 ⟨289510, 4095991, 12, 134⟩ :=
  by refine odd_advance (k := 8192) block249 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block251 : Valid 4112391 ⟨290593, 4112371, 8, 130⟩ :=
  by refine odd_advance (k := 8192) block250 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block252 : Valid 4128775 ⟨291639, 4128767, 4, 93⟩ :=
  by refine odd_advance (k := 8192) block251 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block253 : Valid 4145159 ⟨292689, 4145117, 6, 93⟩ :=
  by refine odd_advance (k := 8192) block252 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block254 : Valid 4161543 ⟨293777, 4161539, 12, 103⟩ :=
  by refine odd_advance (k := 8192) block253 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block255 : Valid 4177927 ⟨294846, 4177913, 4, 122⟩ :=
  by refine odd_advance (k := 8192) block254 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block256 : Valid 4194311 ⟨295946, 4194301, 14, 122⟩ :=
  by refine odd_advance (k := 8192) block255 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block257 : Valid 4210695 ⟨297032, 4210693, 26, 130⟩ :=
  by refine odd_advance (k := 8192) block256 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block258 : Valid 4227079 ⟨298101, 4227077, 16, 103⟩ :=
  by refine odd_advance (k := 8192) block257 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block259 : Valid 4243463 ⟨299160, 4243453, 14, 131⟩ :=
  by refine odd_advance (k := 8192) block258 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block260 : Valid 4259847 ⟨300235, 4259837, 4, 138⟩ :=
  by refine odd_advance (k := 8192) block259 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block261 : Valid 4276231 ⟨301297, 4276213, 2, 160⟩ :=
  by refine odd_advance (k := 8192) block260 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block262 : Valid 4292615 ⟨302351, 4292611, 14, 174⟩ :=
  by refine odd_advance (k := 8192) block261 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block263 : Valid 4308999 ⟨303420, 4308989, 28, 160⟩ :=
  by refine odd_advance (k := 8192) block262 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block264 : Valid 4325383 ⟨304472, 4325359, 8, 167⟩ :=
  by refine odd_advance (k := 8192) block263 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block265 : Valid 4341767 ⟨305562, 4341763, 66, 176⟩ :=
  by refine odd_advance (k := 8192) block264 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block266 : Valid 4358151 ⟨306606, 4358143, 2, 199⟩ :=
  by refine odd_advance (k := 8192) block265 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block267 : Valid 4374535 ⟨307696, 4374527, 6, 196⟩ :=
  by refine odd_advance (k := 8192) block266 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block268 : Valid 4390919 ⟨308757, 4390909, 20, 184⟩ :=
  by refine odd_advance (k := 8192) block267 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block269 : Valid 4407303 ⟨309806, 4407289, 2, 186⟩ :=
  by refine odd_advance (k := 8192) block268 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block270 : Valid 4423687 ⟨310902, 4423681, 8, 211⟩ :=
  by refine odd_advance (k := 8192) block269 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block271 : Valid 4440071 ⟨312001, 4440067, 18, 180⟩ :=
  by refine odd_advance (k := 8192) block270 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block272 : Valid 4456455 ⟨313086, 4456453, 2, 211⟩ :=
  by refine odd_advance (k := 8192) block271 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block273 : Valid 4472839 ⟨314160, 4472827, 6, 231⟩ :=
  by refine odd_advance (k := 8192) block272 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block274 : Valid 4489223 ⟨315259, 4489193, 4, 247⟩ :=
  by refine odd_advance (k := 8192) block273 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block275 : Valid 4505607 ⟨316323, 4505597, 4, 269⟩ :=
  by refine odd_advance (k := 8192) block274 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block276 : Valid 4521991 ⟨317367, 4521977, 4, 254⟩ :=
  by refine odd_advance (k := 8192) block275 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block277 : Valid 4538375 ⟨318407, 4538333, 4, 234⟩ :=
  by refine odd_advance (k := 8192) block276 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block278 : Valid 4554759 ⟨319492, 4554751, 2, 239⟩ :=
  by refine odd_advance (k := 8192) block277 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block279 : Valid 4571143 ⟨320568, 4571107, 6, 218⟩ :=
  by refine odd_advance (k := 8192) block278 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block280 : Valid 4587527 ⟨321633, 4587503, 6, 242⟩ :=
  by refine odd_advance (k := 8192) block279 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block281 : Valid 4603911 ⟨322698, 4603901, 4, 246⟩ :=
  by refine odd_advance (k := 8192) block280 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block282 : Valid 4620295 ⟨323777, 4620289, 6, 230⟩ :=
  by refine odd_advance (k := 8192) block281 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block283 : Valid 4636679 ⟨324835, 4636669, 6, 266⟩ :=
  by refine odd_advance (k := 8192) block282 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block284 : Valid 4653063 ⟨325892, 4653059, 18, 272⟩ :=
  by refine odd_advance (k := 8192) block283 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block285 : Valid 4669447 ⟨326951, 4669429, 18, 308⟩ :=
  by refine odd_advance (k := 8192) block284 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block286 : Valid 4685831 ⟨328041, 4685827, 18, 315⟩ :=
  by refine odd_advance (k := 8192) block285 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block287 : Valid 4702215 ⟨329116, 4702211, 4, 263⟩ :=
  by refine odd_advance (k := 8192) block286 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block288 : Valid 4718599 ⟨330176, 4718579, 10, 273⟩ :=
  by refine odd_advance (k := 8192) block287 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block289 : Valid 4734983 ⟨331257, 4734979, 30, 269⟩ :=
  by refine odd_advance (k := 8192) block288 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block290 : Valid 4751367 ⟨332308, 4751359, 26, 276⟩ :=
  by refine odd_advance (k := 8192) block289 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block291 : Valid 4767751 ⟨333367, 4767673, 12, 286⟩ :=
  by refine odd_advance (k := 8192) block290 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block292 : Valid 4784135 ⟨334420, 4784107, 14, 271⟩ :=
  by refine odd_advance (k := 8192) block291 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block293 : Valid 4800519 ⟨335470, 4800487, 36, 249⟩ :=
  by refine odd_advance (k := 8192) block292 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block294 : Valid 4816903 ⟨336537, 4816901, 4, 252⟩ :=
  by refine odd_advance (k := 8192) block293 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block295 : Valid 4833287 ⟨337599, 4833271, 24, 267⟩ :=
  by refine odd_advance (k := 8192) block294 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block296 : Valid 4849671 ⟨338676, 4849651, 12, 237⟩ :=
  by refine odd_advance (k := 8192) block295 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block297 : Valid 4866055 ⟨339741, 4866049, 2, 235⟩ :=
  by refine odd_advance (k := 8192) block296 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block298 : Valid 4882439 ⟨340814, 4882433, 4, 206⟩ :=
  by refine odd_advance (k := 8192) block297 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block299 : Valid 4898823 ⟨341912, 4898821, 2, 180⟩ :=
  by refine odd_advance (k := 8192) block298 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block300 : Valid 4915207 ⟨342977, 4915171, 18, 177⟩ :=
  by refine odd_advance (k := 8192) block299 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block301 : Valid 4931591 ⟨344032, 4931587, 26, 161⟩ :=
  by refine odd_advance (k := 8192) block300 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block302 : Valid 4947975 ⟨345105, 4947959, 10, 133⟩ :=
  by refine odd_advance (k := 8192) block301 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block303 : Valid 4964359 ⟨346173, 4964341, 24, 117⟩ :=
  by refine odd_advance (k := 8192) block302 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block304 : Valid 4980743 ⟨347258, 4980727, 36, 83⟩ :=
  by refine odd_advance (k := 8192) block303 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block305 : Valid 4997127 ⟨348325, 4997119, 18, 75⟩ :=
  by refine odd_advance (k := 8192) block304 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block306 : Valid 5013511 ⟨349372, 5013479, 22, 102⟩ :=
  by refine odd_advance (k := 8192) block305 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block307 : Valid 5029895 ⟨350443, 5029837, 6, 108⟩ :=
  by refine odd_advance (k := 8192) block306 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block308 : Valid 5046279 ⟨351487, 5046277, 18, 108⟩ :=
  by refine odd_advance (k := 8192) block307 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block309 : Valid 5062663 ⟨352552, 5062661, 12, 101⟩ :=
  by refine odd_advance (k := 8192) block308 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block310 : Valid 5079047 ⟨353609, 5079037, 44, 94⟩ :=
  by refine odd_advance (k := 8192) block309 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block311 : Valid 5095431 ⟨354678, 5095429, 26, 110⟩ :=
  by refine odd_advance (k := 8192) block310 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block312 : Valid 5111815 ⟨355719, 5111791, 30, 139⟩ :=
  by refine odd_advance (k := 8192) block311 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block313 : Valid 5128199 ⟨356780, 5128153, 90, 177⟩ :=
  by refine odd_advance (k := 8192) block312 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block314 : Valid 5144583 ⟨357853, 5144569, 2, 173⟩ :=
  by refine odd_advance (k := 8192) block313 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block315 : Valid 5160967 ⟨358906, 5160959, 18, 165⟩ :=
  by refine odd_advance (k := 8192) block314 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block316 : Valid 5177351 ⟨359951, 5177339, 12, 180⟩ :=
  by refine odd_advance (k := 8192) block315 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block317 : Valid 5193735 ⟨360995, 5193733, 14, 182⟩ :=
  by refine odd_advance (k := 8192) block316 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block318 : Valid 5210119 ⟨362074, 5210099, 12, 194⟩ :=
  by refine odd_advance (k := 8192) block317 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block319 : Valid 5226503 ⟨363139, 5226491, 12, 189⟩ :=
  by refine odd_advance (k := 8192) block318 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block320 : Valid 5242887 ⟨364195, 5242883, 6, 182⟩ :=
  by refine odd_advance (k := 8192) block319 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block321 : Valid 5259271 ⟨365268, 5259269, 6, 167⟩ :=
  by refine odd_advance (k := 8192) block320 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block322 : Valid 5275655 ⟨366337, 5275639, 56, 149⟩ :=
  by refine odd_advance (k := 8192) block321 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block323 : Valid 5292039 ⟨367389, 5292031, 14, 159⟩ :=
  by refine odd_advance (k := 8192) block322 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block324 : Valid 5308423 ⟨368456, 5308417, 38, 145⟩ :=
  by refine odd_advance (k := 8192) block323 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block325 : Valid 5324807 ⟨369492, 5324801, 12, 144⟩ :=
  by refine odd_advance (k := 8192) block324 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block326 : Valid 5341191 ⟨370564, 5341187, 10, 140⟩ :=
  by refine odd_advance (k := 8192) block325 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block327 : Valid 5357575 ⟨371616, 5357557, 20, 176⟩ :=
  by refine odd_advance (k := 8192) block326 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block328 : Valid 5373959 ⟨372662, 5373931, 8, 174⟩ :=
  by refine odd_advance (k := 8192) block327 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block329 : Valid 5390343 ⟨373744, 5390327, 4, 156⟩ :=
  by refine odd_advance (k := 8192) block328 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block330 : Valid 5406727 ⟨374777, 5406719, 12, 157⟩ :=
  by refine odd_advance (k := 8192) block329 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block331 : Valid 5423111 ⟨375839, 5423071, 14, 127⟩ :=
  by refine odd_advance (k := 8192) block330 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block332 : Valid 5439495 ⟨376902, 5439479, 16, 132⟩ :=
  by refine odd_advance (k := 8192) block331 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block333 : Valid 5455879 ⟨377956, 5455867, 8, 151⟩ :=
  by refine odd_advance (k := 8192) block332 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block334 : Valid 5472263 ⟨379013, 5472239, 12, 169⟩ :=
  by refine odd_advance (k := 8192) block333 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block335 : Valid 5488647 ⟨380060, 5488607, 6, 173⟩ :=
  by refine odd_advance (k := 8192) block334 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block336 : Valid 5505031 ⟨381112, 5505023, 22, 159⟩ :=
  by refine odd_advance (k := 8192) block335 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block337 : Valid 5521415 ⟨382157, 5521393, 2, 149⟩ :=
  by refine odd_advance (k := 8192) block336 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block338 : Valid 5537799 ⟨383217, 5537789, 6, 134⟩ :=
  by refine odd_advance (k := 8192) block337 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block339 : Valid 5554183 ⟨384249, 5554169, 6, 165⟩ :=
  by refine odd_advance (k := 8192) block338 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block340 : Valid 5570567 ⟨385310, 5570533, 14, 173⟩ :=
  by refine odd_advance (k := 8192) block339 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block341 : Valid 5586951 ⟨386359, 5586943, 60, 167⟩ :=
  by refine odd_advance (k := 8192) block340 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block342 : Valid 5603335 ⟨387407, 5603291, 24, 197⟩ :=
  by refine odd_advance (k := 8192) block341 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block343 : Valid 5619719 ⟨388459, 5619709, 6, 172⟩ :=
  by refine odd_advance (k := 8192) block342 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block344 : Valid 5636103 ⟨389512, 5636077, 8, 183⟩ :=
  by refine odd_advance (k := 8192) block343 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block345 : Valid 5652487 ⟨390543, 5652469, 38, 161⟩ :=
  by refine odd_advance (k := 8192) block344 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block346 : Valid 5668871 ⟨391581, 5668867, 38, 153⟩ :=
  by refine odd_advance (k := 8192) block345 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block347 : Valid 5685255 ⟨392625, 5685241, 14, 131⟩ :=
  by refine odd_advance (k := 8192) block346 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block348 : Valid 5701639 ⟨393710, 5701637, 10, 183⟩ :=
  by refine odd_advance (k := 8192) block347 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block349 : Valid 5718023 ⟨394771, 5717977, 14, 178⟩ :=
  by refine odd_advance (k := 8192) block348 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block350 : Valid 5734407 ⟨395816, 5734357, 14, 210⟩ :=
  by refine odd_advance (k := 8192) block349 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block351 : Valid 5750791 ⟨396867, 5750747, 10, 190⟩ :=
  by refine odd_advance (k := 8192) block350 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block352 : Valid 5767175 ⟨397907, 5767171, 2, 189⟩ :=
  by refine odd_advance (k := 8192) block351 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block353 : Valid 5783559 ⟨398948, 5783551, 2, 214⟩ :=
  by refine odd_advance (k := 8192) block352 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block354 : Valid 5799943 ⟨399987, 5799931, 2, 200⟩ :=
  by refine odd_advance (k := 8192) block353 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block355 : Valid 5816327 ⟨401051, 5816303, 36, 192⟩ :=
  by refine odd_advance (k := 8192) block354 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block356 : Valid 5832711 ⟨402094, 5832709, 30, 197⟩ :=
  by refine odd_advance (k := 8192) block355 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block357 : Valid 5849095 ⟨403146, 5849089, 2, 201⟩ :=
  by refine odd_advance (k := 8192) block356 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block358 : Valid 5865479 ⟨404178, 5865473, 6, 192⟩ :=
  by refine odd_advance (k := 8192) block357 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block359 : Valid 5881863 ⟨405237, 5881831, 8, 222⟩ :=
  by refine odd_advance (k := 8192) block358 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block360 : Valid 5898247 ⟨406314, 5898209, 10, 228⟩ :=
  by refine odd_advance (k := 8192) block359 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block361 : Valid 5914631 ⟨407392, 5914627, 18, 199⟩ :=
  by refine odd_advance (k := 8192) block360 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block362 : Valid 5931015 ⟨408458, 5930963, 6, 165⟩ :=
  by refine odd_advance (k := 8192) block361 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block363 : Valid 5947399 ⟨409507, 5947397, 6, 164⟩ :=
  by refine odd_advance (k := 8192) block362 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block364 : Valid 5963783 ⟨410553, 5963773, 12, 154⟩ :=
  by refine odd_advance (k := 8192) block363 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block365 : Valid 5980167 ⟨411588, 5980151, 22, 153⟩ :=
  by refine odd_advance (k := 8192) block364 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block366 : Valid 5996551 ⟨412628, 5996539, 12, 135⟩ :=
  by refine odd_advance (k := 8192) block365 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block367 : Valid 6012935 ⟨413694, 6012899, 6, 171⟩ :=
  by refine odd_advance (k := 8192) block366 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block368 : Valid 6029319 ⟨414770, 6029299, 18, 203⟩ :=
  by refine odd_advance (k := 8192) block367 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block369 : Valid 6045703 ⟨415781, 6045701, 22, 190⟩ :=
  by refine odd_advance (k := 8192) block368 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block370 : Valid 6062087 ⟨416824, 6062053, 14, 227⟩ :=
  by refine odd_advance (k := 8192) block369 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block371 : Valid 6078471 ⟨417872, 6078451, 12, 248⟩ :=
  by refine odd_advance (k := 8192) block370 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block372 : Valid 6094855 ⟨418898, 6094807, 20, 273⟩ :=
  by refine odd_advance (k := 8192) block371 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block373 : Valid 6111239 ⟨419976, 6111233, 4, 278⟩ :=
  by refine odd_advance (k := 8192) block372 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block374 : Valid 6127623 ⟨421015, 6127609, 6, 311⟩ :=
  by refine odd_advance (k := 8192) block373 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block375 : Valid 6144007 ⟨422062, 6144001, 2, 328⟩ :=
  by refine odd_advance (k := 8192) block374 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block376 : Valid 6160391 ⟨423118, 6160381, 2, 339⟩ :=
  by refine odd_advance (k := 8192) block375 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block377 : Valid 6176775 ⟨424171, 6176747, 6, 341⟩ :=
  by refine odd_advance (k := 8192) block376 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block378 : Valid 6193159 ⟨425185, 6193157, 24, 371⟩ :=
  by refine odd_advance (k := 8192) block377 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block379 : Valid 6209543 ⟨426258, 6209537, 10, 357⟩ :=
  by refine odd_advance (k := 8192) block378 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block380 : Valid 6225927 ⟨427275, 6225917, 18, 361⟩ :=
  by refine odd_advance (k := 8192) block379 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block381 : Valid 6242311 ⟨428334, 6242263, 2, 378⟩ :=
  by refine odd_advance (k := 8192) block380 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block382 : Valid 6258695 ⟨429386, 6258689, 12, 379⟩ :=
  by refine odd_advance (k := 8192) block381 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block383 : Valid 6275079 ⟨430437, 6275077, 24, 343⟩ :=
  by refine odd_advance (k := 8192) block382 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block384 : Valid 6291463 ⟨431501, 6291449, 12, 332⟩ :=
  by refine odd_advance (k := 8192) block383 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block385 : Valid 6307847 ⟨432589, 6307841, 10, 308⟩ :=
  by refine odd_advance (k := 8192) block384 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block386 : Valid 6324231 ⟨433627, 6324223, 20, 334⟩ :=
  by refine odd_advance (k := 8192) block385 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block387 : Valid 6340615 ⟨434668, 6340597, 24, 335⟩ :=
  by refine odd_advance (k := 8192) block386 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block388 : Valid 6356999 ⟨435710, 6356983, 2, 346⟩ :=
  by refine odd_advance (k := 8192) block387 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block389 : Valid 6373383 ⟨436729, 6373363, 26, 329⟩ :=
  by refine odd_advance (k := 8192) block388 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block390 : Valid 6389767 ⟨437743, 6389749, 8, 298⟩ :=
  by refine odd_advance (k := 8192) block389 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block391 : Valid 6406151 ⟨438799, 6406123, 12, 308⟩ :=
  by refine odd_advance (k := 8192) block390 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block392 : Valid 6422535 ⟨439839, 6422531, 12, 309⟩ :=
  by refine odd_advance (k := 8192) block391 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block393 : Valid 6438919 ⟨440861, 6438911, 18, 350⟩ :=
  by refine odd_advance (k := 8192) block392 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block394 : Valid 6455303 ⟨441921, 6455297, 34, 358⟩ :=
  by refine odd_advance (k := 8192) block393 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block395 : Valid 6471687 ⟨442962, 6471677, 10, 369⟩ :=
  by refine odd_advance (k := 8192) block394 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block396 : Valid 6488071 ⟨443986, 6488023, 20, 354⟩ :=
  by refine odd_advance (k := 8192) block395 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block397 : Valid 6504455 ⟨445060, 6504419, 18, 374⟩ :=
  by refine odd_advance (k := 8192) block396 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block398 : Valid 6520839 ⟨446095, 6520837, 6, 335⟩ :=
  by refine odd_advance (k := 8192) block397 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block399 : Valid 6537223 ⟨447139, 6537217, 6, 340⟩ :=
  by refine odd_advance (k := 8192) block398 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block400 : Valid 6553607 ⟨448181, 6553577, 6, 317⟩ :=
  by refine odd_advance (k := 8192) block399 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block401 : Valid 6569991 ⟨449226, 6569987, 16, 312⟩ :=
  by refine odd_advance (k := 8192) block400 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block402 : Valid 6586375 ⟨450297, 6586373, 16, 307⟩ :=
  by refine odd_advance (k := 8192) block401 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block403 : Valid 6602759 ⟨451338, 6602753, 16, 312⟩ :=
  by refine odd_advance (k := 8192) block402 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block404 : Valid 6619143 ⟨452413, 6619141, 2, 326⟩ :=
  by refine odd_advance (k := 8192) block403 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block405 : Valid 6635527 ⟨453415, 6635521, 8, 357⟩ :=
  by refine odd_advance (k := 8192) block404 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block406 : Valid 6651911 ⟨454451, 6651907, 50, 387⟩ :=
  by refine odd_advance (k := 8192) block405 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block407 : Valid 6668295 ⟨455485, 6668273, 4, 401⟩ :=
  by refine odd_advance (k := 8192) block406 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block408 : Valid 6684679 ⟨456518, 6684677, 4, 389⟩ :=
  by refine odd_advance (k := 8192) block407 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block409 : Valid 6701063 ⟨457563, 6701039, 10, 390⟩ :=
  by refine odd_advance (k := 8192) block408 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block410 : Valid 6717447 ⟨458635, 6717433, 6, 370⟩ :=
  by refine odd_advance (k := 8192) block409 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block411 : Valid 6733831 ⟨459678, 6733823, 6, 363⟩ :=
  by refine odd_advance (k := 8192) block410 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block412 : Valid 6750215 ⟨460717, 6750209, 6, 348⟩ :=
  by refine odd_advance (k := 8192) block411 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block413 : Valid 6766599 ⟨461773, 6766583, 4, 350⟩ :=
  by refine odd_advance (k := 8192) block412 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block414 : Valid 6782983 ⟨462805, 6782977, 8, 370⟩ :=
  by refine odd_advance (k := 8192) block413 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block415 : Valid 6799367 ⟨463830, 6799363, 20, 381⟩ :=
  by refine odd_advance (k := 8192) block414 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block416 : Valid 6815751 ⟨464881, 6815749, 8, 396⟩ :=
  by refine odd_advance (k := 8192) block415 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block417 : Valid 6832135 ⟨465924, 6832103, 4, 379⟩ :=
  by refine odd_advance (k := 8192) block416 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block418 : Valid 6848519 ⟨466968, 6848509, 26, 391⟩ :=
  by refine odd_advance (k := 8192) block417 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block419 : Valid 6864903 ⟨468043, 6864881, 28, 389⟩ :=
  by refine odd_advance (k := 8192) block418 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block420 : Valid 6881287 ⟨469088, 6881269, 6, 370⟩ :=
  by refine odd_advance (k := 8192) block419 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block421 : Valid 6897671 ⟨470141, 6897659, 16, 392⟩ :=
  by refine odd_advance (k := 8192) block420 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block422 : Valid 6914055 ⟨471171, 6914021, 18, 409⟩ :=
  by refine odd_advance (k := 8192) block421 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block423 : Valid 6930439 ⟨472202, 6930431, 22, 395⟩ :=
  by refine odd_advance (k := 8192) block422 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block424 : Valid 6946823 ⟨473247, 6946817, 4, 390⟩ :=
  by refine odd_advance (k := 8192) block423 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block425 : Valid 6963207 ⟨474315, 6963199, 20, 365⟩ :=
  by refine odd_advance (k := 8192) block424 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block426 : Valid 6979591 ⟨475355, 6979579, 6, 345⟩ :=
  by refine odd_advance (k := 8192) block425 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block427 : Valid 6995975 ⟨476387, 6995957, 6, 368⟩ :=
  by refine odd_advance (k := 8192) block426 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block428 : Valid 7012359 ⟨477414, 7012337, 4, 351⟩ :=
  by refine odd_advance (k := 8192) block427 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block429 : Valid 7028743 ⟨478480, 7028741, 22, 371⟩ :=
  by refine odd_advance (k := 8192) block428 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block430 : Valid 7045127 ⟨479542, 7045111, 2, 364⟩ :=
  by refine odd_advance (k := 8192) block429 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block431 : Valid 7061511 ⟨480584, 7061501, 12, 350⟩ :=
  by refine odd_advance (k := 8192) block430 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block432 : Valid 7077895 ⟨481615, 7077893, 10, 382⟩ :=
  by refine odd_advance (k := 8192) block431 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block433 : Valid 7094279 ⟨482658, 7094251, 18, 394⟩ :=
  by refine odd_advance (k := 8192) block432 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block434 : Valid 7110663 ⟨483716, 7110661, 2, 404⟩ :=
  by refine odd_advance (k := 8192) block433 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block435 : Valid 7127047 ⟨484730, 7127039, 12, 411⟩ :=
  by refine odd_advance (k := 8192) block434 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block436 : Valid 7143431 ⟨485754, 7143421, 2, 444⟩ :=
  by refine odd_advance (k := 8192) block435 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block437 : Valid 7159815 ⟨486795, 7159813, 2, 462⟩ :=
  by refine odd_advance (k := 8192) block436 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block438 : Valid 7176199 ⟨487819, 7176181, 2, 468⟩ :=
  by refine odd_advance (k := 8192) block437 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block439 : Valid 7192583 ⟨488857, 7192579, 6, 491⟩ :=
  by refine odd_advance (k := 8192) block438 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block440 : Valid 7208967 ⟨489886, 7208951, 10, 519⟩ :=
  by refine odd_advance (k := 8192) block439 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block441 : Valid 7225351 ⟨490926, 7225349, 22, 509⟩ :=
  by refine odd_advance (k := 8192) block440 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block442 : Valid 7241735 ⟨491959, 7241723, 22, 502⟩ :=
  by refine odd_advance (k := 8192) block441 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block443 : Valid 7258119 ⟨493001, 7258109, 16, 514⟩ :=
  by refine odd_advance (k := 8192) block442 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block444 : Valid 7274503 ⟨494050, 7274489, 10, 529⟩ :=
  by refine odd_advance (k := 8192) block443 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block445 : Valid 7290887 ⟨495089, 7290883, 20, 535⟩ :=
  by refine odd_advance (k := 8192) block444 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block446 : Valid 7307271 ⟨496117, 7307239, 20, 521⟩ :=
  by refine odd_advance (k := 8192) block445 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block447 : Valid 7323655 ⟨497155, 7323647, 24, 499⟩ :=
  by refine odd_advance (k := 8192) block446 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block448 : Valid 7340039 ⟨498177, 7340033, 24, 479⟩ :=
  by refine odd_advance (k := 8192) block447 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block449 : Valid 7356423 ⟨499213, 7356421, 12, 520⟩ :=
  by refine odd_advance (k := 8192) block448 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block450 : Valid 7372807 ⟨500241, 7372753, 32, 523⟩ :=
  by refine odd_advance (k := 8192) block449 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block451 : Valid 7389191 ⟨501293, 7389181, 32, 496⟩ :=
  by refine odd_advance (k := 8192) block450 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block452 : Valid 7405575 ⟨502304, 7405571, 24, 499⟩ :=
  by refine odd_advance (k := 8192) block451 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block453 : Valid 7421959 ⟨503345, 7421923, 32, 497⟩ :=
  by refine odd_advance (k := 8192) block452 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block454 : Valid 7438343 ⟨504379, 7438339, 2, 475⟩ :=
  by refine odd_advance (k := 8192) block453 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block455 : Valid 7454727 ⟨505432, 7454701, 50, 510⟩ :=
  by refine odd_advance (k := 8192) block454 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block456 : Valid 7471111 ⟨506438, 7471099, 18, 506⟩ :=
  by refine odd_advance (k := 8192) block455 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block457 : Valid 7487495 ⟨507492, 7487453, 4, 497⟩ :=
  by refine odd_advance (k := 8192) block456 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block458 : Valid 7503879 ⟨508496, 7503877, 8, 511⟩ :=
  by refine odd_advance (k := 8192) block457 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block459 : Valid 7520263 ⟨509526, 7520221, 12, 497⟩ :=
  by refine odd_advance (k := 8192) block458 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block460 : Valid 7536647 ⟨510552, 7536637, 48, 519⟩ :=
  by refine odd_advance (k := 8192) block459 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block461 : Valid 7553031 ⟨511619, 7553027, 10, 533⟩ :=
  by refine odd_advance (k := 8192) block460 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block462 : Valid 7569415 ⟨512631, 7569409, 20, 526⟩ :=
  by refine odd_advance (k := 8192) block461 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block463 : Valid 7585799 ⟨513644, 7585789, 18, 541⟩ :=
  by refine odd_advance (k := 8192) block462 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block464 : Valid 7602183 ⟨514704, 7602151, 8, 548⟩ :=
  by refine odd_advance (k := 8192) block463 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block465 : Valid 7618567 ⟨515748, 7618549, 2, 509⟩ :=
  by refine odd_advance (k := 8192) block464 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block466 : Valid 7634951 ⟨516786, 7634933, 4, 518⟩ :=
  by refine odd_advance (k := 8192) block465 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block467 : Valid 7651335 ⟨517817, 7651289, 12, 520⟩ :=
  by refine odd_advance (k := 8192) block466 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block468 : Valid 7667719 ⟨518854, 7667713, 2, 545⟩ :=
  by refine odd_advance (k := 8192) block467 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block469 : Valid 7684103 ⟨519883, 7684091, 4, 575⟩ :=
  by refine odd_advance (k := 8192) block468 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block470 : Valid 7700487 ⟨520938, 7700479, 8, 589⟩ :=
  by refine odd_advance (k := 8192) block469 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block471 : Valid 7716871 ⟨521963, 7716847, 14, 589⟩ :=
  by refine odd_advance (k := 8192) block470 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block472 : Valid 7733255 ⟨522988, 7733251, 18, 572⟩ :=
  by refine odd_advance (k := 8192) block471 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block473 : Valid 7749639 ⟨524006, 7749611, 18, 584⟩ :=
  by refine odd_advance (k := 8192) block472 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block474 : Valid 7766023 ⟨525034, 7766021, 12, 569⟩ :=
  by refine odd_advance (k := 8192) block473 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block475 : Valid 7782407 ⟨526068, 7782403, 26, 587⟩ :=
  by refine odd_advance (k := 8192) block474 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block476 : Valid 7798791 ⟨527071, 7798783, 30, 596⟩ :=
  by refine odd_advance (k := 8192) block475 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block477 : Valid 7815175 ⟨528136, 7815169, 6, 611⟩ :=
  by refine odd_advance (k := 8192) block476 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block478 : Valid 7831559 ⟨529147, 7831517, 6, 637⟩ :=
  by refine odd_advance (k := 8192) block477 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block479 : Valid 7847943 ⟨530217, 7847941, 14, 677⟩ :=
  by refine odd_advance (k := 8192) block478 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block480 : Valid 7864327 ⟨531251, 7864301, 10, 696⟩ :=
  by refine odd_advance (k := 8192) block479 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block481 : Valid 7880711 ⟨532285, 7880693, 22, 720⟩ :=
  by refine odd_advance (k := 8192) block480 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block482 : Valid 7897095 ⟨533327, 7897063, 14, 712⟩ :=
  by refine odd_advance (k := 8192) block481 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block483 : Valid 7913479 ⟨534348, 7913473, 6, 699⟩ :=
  by refine odd_advance (k := 8192) block482 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block484 : Valid 7929863 ⟨535374, 7929833, 4, 694⟩ :=
  by refine odd_advance (k := 8192) block483 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block485 : Valid 7946247 ⟨536416, 7946233, 44, 724⟩ :=
  by refine odd_advance (k := 8192) block484 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block486 : Valid 7962631 ⟨537430, 7962607, 14, 721⟩ :=
  by refine odd_advance (k := 8192) block485 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block487 : Valid 7979015 ⟨538473, 7979009, 28, 704⟩ :=
  by refine odd_advance (k := 8192) block486 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block488 : Valid 7995399 ⟨539493, 7995397, 6, 688⟩ :=
  by refine odd_advance (k := 8192) block487 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block489 : Valid 8011783 ⟨540516, 8011781, 18, 687⟩ :=
  by refine odd_advance (k := 8192) block488 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block490 : Valid 8028167 ⟨541541, 8028151, 30, 670⟩ :=
  by refine odd_advance (k := 8192) block489 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block491 : Valid 8044551 ⟨542557, 8044529, 22, 650⟩ :=
  by refine odd_advance (k := 8192) block490 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block492 : Valid 8060935 ⟨543604, 8060891, 10, 661⟩ :=
  by refine odd_advance (k := 8192) block491 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block493 : Valid 8077319 ⟨544629, 8077271, 12, 672⟩ :=
  by refine odd_advance (k := 8192) block492 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block494 : Valid 8093703 ⟨545637, 8093699, 10, 667⟩ :=
  by refine odd_advance (k := 8192) block493 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block495 : Valid 8110087 ⟨546645, 8110043, 10, 670⟩ :=
  by refine odd_advance (k := 8192) block494 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block496 : Valid 8126471 ⟨547711, 8126453, 4, 666⟩ :=
  by refine odd_advance (k := 8192) block495 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block497 : Valid 8142855 ⟨548711, 8142853, 14, 700⟩ :=
  by refine odd_advance (k := 8192) block496 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block498 : Valid 8159239 ⟨549752, 8159233, 14, 694⟩ :=
  by refine odd_advance (k := 8192) block497 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block499 : Valid 8175623 ⟨550772, 8175619, 42, 670⟩ :=
  by refine odd_advance (k := 8192) block498 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block500 : Valid 8192007 ⟨551814, 8192003, 12, 698⟩ :=
  by refine odd_advance (k := 8192) block499 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block501 : Valid 8208391 ⟨552857, 8208383, 6, 715⟩ :=
  by refine odd_advance (k := 8192) block500 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block502 : Valid 8224775 ⟨553882, 8224763, 12, 739⟩ :=
  by refine odd_advance (k := 8192) block501 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block503 : Valid 8241159 ⟨554924, 8241143, 4, 730⟩ :=
  by refine odd_advance (k := 8192) block502 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block504 : Valid 8257543 ⟨555941, 8257537, 6, 716⟩ :=
  by refine odd_advance (k := 8192) block503 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block505 : Valid 8273927 ⟨556957, 8273921, 22, 704⟩ :=
  by refine odd_advance (k := 8192) block504 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block506 : Valid 8290311 ⟨557991, 8290309, 12, 715⟩ :=
  by refine odd_advance (k := 8192) block505 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block507 : Valid 8306695 ⟨559034, 8306687, 6, 724⟩ :=
  by refine odd_advance (k := 8192) block506 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block508 : Valid 8323079 ⟨560058, 8323069, 26, 725⟩ :=
  by refine odd_advance (k := 8192) block507 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block509 : Valid 8339463 ⟨561069, 8339453, 4, 733⟩ :=
  by refine odd_advance (k := 8192) block508 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block510 : Valid 8355847 ⟨562128, 8355827, 10, 723⟩ :=
  by refine odd_advance (k := 8192) block509 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block511 : Valid 8372231 ⟨563125, 8372227, 8, 726⟩ :=
  by refine odd_advance (k := 8192) block510 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block512 : Valid 8388615 ⟨564162, 8388593, 6, 744⟩ :=
  by refine odd_advance (k := 8192) block511 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block513 : Valid 8404999 ⟨565184, 8404997, 4, 745⟩ :=
  by refine odd_advance (k := 8192) block512 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block514 : Valid 8421383 ⟨566213, 8421251, 10, 725⟩ :=
  by refine odd_advance (k := 8192) block513 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block515 : Valid 8437767 ⟨567227, 8437733, 6, 736⟩ :=
  by refine odd_advance (k := 8192) block514 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block516 : Valid 8454151 ⟨568233, 8454143, 4, 772⟩ :=
  by refine odd_advance (k := 8192) block515 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block517 : Valid 8470535 ⟨569251, 8470531, 24, 773⟩ :=
  by refine odd_advance (k := 8192) block516 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block518 : Valid 8486919 ⟨570304, 8486917, 14, 766⟩ :=
  by refine odd_advance (k := 8192) block517 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block519 : Valid 8503303 ⟨571333, 8503289, 6, 750⟩ :=
  by refine odd_advance (k := 8192) block518 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block520 : Valid 8519687 ⟨572365, 8519681, 34, 774⟩ :=
  by refine odd_advance (k := 8192) block519 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block521 : Valid 8536071 ⟨573414, 8536069, 26, 790⟩ :=
  by refine odd_advance (k := 8192) block520 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block522 : Valid 8552455 ⟨574441, 8552443, 6, 787⟩ :=
  by refine odd_advance (k := 8192) block521 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block523 : Valid 8568839 ⟨575459, 8568823, 36, 792⟩ :=
  by refine odd_advance (k := 8192) block522 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block524 : Valid 8585223 ⟨576519, 8585209, 18, 827⟩ :=
  by refine odd_advance (k := 8192) block523 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block525 : Valid 8601607 ⟨577540, 8601587, 6, 847⟩ :=
  by refine odd_advance (k := 8192) block524 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block526 : Valid 8617991 ⟨578579, 8617949, 6, 870⟩ :=
  by refine odd_advance (k := 8192) block525 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block527 : Valid 8634375 ⟨579591, 8634371, 12, 845⟩ :=
  by refine odd_advance (k := 8192) block526 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block528 : Valid 8650759 ⟨580619, 8650753, 26, 814⟩ :=
  by refine odd_advance (k := 8192) block527 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block529 : Valid 8667143 ⟨581656, 8667137, 16, 812⟩ :=
  by refine odd_advance (k := 8192) block528 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block530 : Valid 8683527 ⟨582667, 8683523, 6, 801⟩ :=
  by refine odd_advance (k := 8192) block529 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block531 : Valid 8699911 ⟨583705, 8699893, 14, 812⟩ :=
  by refine odd_advance (k := 8192) block530 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block532 : Valid 8716295 ⟨584751, 8716289, 6, 819⟩ :=
  by refine odd_advance (k := 8192) block531 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block533 : Valid 8732679 ⟨585791, 8732677, 24, 803⟩ :=
  by refine odd_advance (k := 8192) block532 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block534 : Valid 8749063 ⟨586798, 8749049, 30, 775⟩ :=
  by refine odd_advance (k := 8192) block533 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block535 : Valid 8765447 ⟨587844, 8765437, 8, 745⟩ :=
  by refine odd_advance (k := 8192) block534 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block536 : Valid 8781831 ⟨588866, 8781797, 4, 739⟩ :=
  by refine odd_advance (k := 8192) block535 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block537 : Valid 8798215 ⟨589895, 8798201, 28, 766⟩ :=
  by refine odd_advance (k := 8192) block536 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block538 : Valid 8814599 ⟨590909, 8814593, 16, 773⟩ :=
  by refine odd_advance (k := 8192) block537 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block539 : Valid 8830983 ⟨591932, 8830961, 4, 779⟩ :=
  by refine odd_advance (k := 8192) block538 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block540 : Valid 8847367 ⟨592936, 8847359, 6, 780⟩ :=
  by refine odd_advance (k := 8192) block539 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block541 : Valid 8863751 ⟨593957, 8863703, 6, 756⟩ :=
  by refine odd_advance (k := 8192) block540 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block542 : Valid 8880135 ⟨594979, 8880107, 6, 748⟩ :=
  by refine odd_advance (k := 8192) block541 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block543 : Valid 8896519 ⟨596001, 8896507, 20, 771⟩ :=
  by refine odd_advance (k := 8192) block542 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block544 : Valid 8912903 ⟨597015, 8912887, 24, 766⟩ :=
  by refine odd_advance (k := 8192) block543 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block545 : Valid 8929287 ⟨598070, 8929253, 22, 728⟩ :=
  by refine odd_advance (k := 8192) block544 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block546 : Valid 8945671 ⟨599086, 8945669, 6, 734⟩ :=
  by refine odd_advance (k := 8192) block545 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block547 : Valid 8962055 ⟨600099, 8962039, 12, 726⟩ :=
  by refine odd_advance (k := 8192) block546 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block548 : Valid 8978439 ⟨601107, 8978381, 4, 701⟩ :=
  by refine odd_advance (k := 8192) block547 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block549 : Valid 8994823 ⟨602154, 8994781, 2, 673⟩ :=
  by refine odd_advance (k := 8192) block548 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block550 : Valid 9011207 ⟨603142, 9011201, 18, 665⟩ :=
  by refine odd_advance (k := 8192) block549 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block551 : Valid 9027591 ⟨604155, 9027587, 28, 665⟩ :=
  by refine odd_advance (k := 8192) block550 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block552 : Valid 9043975 ⟨605169, 9043967, 4, 658⟩ :=
  by refine odd_advance (k := 8192) block551 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block553 : Valid 9060359 ⟨606181, 9060349, 26, 659⟩ :=
  by refine odd_advance (k := 8192) block552 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block554 : Valid 9076743 ⟨607197, 9076733, 10, 654⟩ :=
  by refine odd_advance (k := 8192) block553 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block555 : Valid 9093127 ⟨608243, 9093121, 12, 651⟩ :=
  by refine odd_advance (k := 8192) block554 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block556 : Valid 9109511 ⟨609267, 9109483, 14, 652⟩ :=
  by refine odd_advance (k := 8192) block555 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block557 : Valid 9125895 ⟨610262, 9125891, 4, 645⟩ :=
  by refine odd_advance (k := 8192) block556 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block558 : Valid 9142279 ⟨611305, 9142229, 22, 648⟩ :=
  by refine odd_advance (k := 8192) block557 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block559 : Valid 9158663 ⟨612311, 9158651, 52, 680⟩ :=
  by refine odd_advance (k := 8192) block558 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block560 : Valid 9175047 ⟨613333, 9175037, 24, 687⟩ :=
  by refine odd_advance (k := 8192) block559 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block561 : Valid 9191431 ⟨614373, 9191423, 6, 655⟩ :=
  by refine odd_advance (k := 8192) block560 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block562 : Valid 9207815 ⟨615392, 9207787, 14, 655⟩ :=
  by refine odd_advance (k := 8192) block561 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block563 : Valid 9224199 ⟨616438, 9224197, 6, 646⟩ :=
  by refine odd_advance (k := 8192) block562 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block564 : Valid 9240583 ⟨617463, 9240523, 14, 609⟩ :=
  by refine odd_advance (k := 8192) block563 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block565 : Valid 9256967 ⟨618492, 9256963, 6, 618⟩ :=
  by refine odd_advance (k := 8192) block564 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block566 : Valid 9273351 ⟨619510, 9273323, 6, 606⟩ :=
  by refine odd_advance (k := 8192) block565 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block567 : Valid 9289735 ⟨620525, 9289733, 70, 630⟩ :=
  by refine odd_advance (k := 8192) block566 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block568 : Valid 9306119 ⟨621558, 9306097, 18, 630⟩ :=
  by refine odd_advance (k := 8192) block567 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block569 : Valid 9322503 ⟨622560, 9322501, 8, 620⟩ :=
  by refine odd_advance (k := 8192) block568 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block570 : Valid 9338887 ⟨623600, 9338881, 18, 651⟩ :=
  by refine odd_advance (k := 8192) block569 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block571 : Valid 9355271 ⟨624624, 9355267, 18, 661⟩ :=
  by refine odd_advance (k := 8192) block570 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block572 : Valid 9371655 ⟨625656, 9371651, 22, 644⟩ :=
  by refine odd_advance (k := 8192) block571 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block573 : Valid 9388039 ⟨626658, 9388031, 24, 665⟩ :=
  by refine odd_advance (k := 8192) block572 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block574 : Valid 9404423 ⟨627669, 9404399, 6, 713⟩ :=
  by refine odd_advance (k := 8192) block573 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block575 : Valid 9420807 ⟨628687, 9420793, 36, 735⟩ :=
  by refine odd_advance (k := 8192) block574 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block576 : Valid 9437191 ⟨629686, 9437189, 10, 726⟩ :=
  by refine odd_advance (k := 8192) block575 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block577 : Valid 9453575 ⟨630704, 9453569, 10, 736⟩ :=
  by refine odd_advance (k := 8192) block576 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block578 : Valid 9469959 ⟨631719, 9469939, 2, 714⟩ :=
  by refine odd_advance (k := 8192) block577 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block579 : Valid 9486343 ⟨632731, 9486331, 14, 726⟩ :=
  by refine odd_advance (k := 8192) block578 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block580 : Valid 9502727 ⟨633755, 9502723, 2, 721⟩ :=
  by refine odd_advance (k := 8192) block579 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block581 : Valid 9519111 ⟨634771, 9519109, 36, 726⟩ :=
  by refine odd_advance (k := 8192) block580 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block582 : Valid 9535495 ⟨635803, 9535469, 18, 748⟩ :=
  by refine odd_advance (k := 8192) block581 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block583 : Valid 9551879 ⟨636803, 9551837, 4, 726⟩ :=
  by refine odd_advance (k := 8192) block582 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block584 : Valid 9568263 ⟨637820, 9568259, 40, 741⟩ :=
  by refine odd_advance (k := 8192) block583 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block585 : Valid 9584647 ⟨638885, 9584639, 6, 715⟩ :=
  by refine odd_advance (k := 8192) block584 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block586 : Valid 9601031 ⟨639915, 9601027, 14, 692⟩ :=
  by refine odd_advance (k := 8192) block585 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block587 : Valid 9617415 ⟨640926, 9617371, 2, 681⟩ :=
  by refine odd_advance (k := 8192) block586 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block588 : Valid 9633799 ⟨641939, 9633797, 10, 702⟩ :=
  by refine odd_advance (k := 8192) block587 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block589 : Valid 9650183 ⟨642972, 9650171, 4, 695⟩ :=
  by refine odd_advance (k := 8192) block588 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block590 : Valid 9666567 ⟨643991, 9666563, 12, 695⟩ :=
  by refine odd_advance (k := 8192) block589 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block591 : Valid 9682951 ⟨645019, 9682919, 18, 693⟩ :=
  by refine odd_advance (k := 8192) block590 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block592 : Valid 9699335 ⟨646005, 9699331, 8, 712⟩ :=
  by refine odd_advance (k := 8192) block591 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block593 : Valid 9715719 ⟨647024, 9715709, 12, 708⟩ :=
  by refine odd_advance (k := 8192) block592 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block594 : Valid 9732103 ⟨648052, 9732097, 6, 720⟩ :=
  by refine odd_advance (k := 8192) block593 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block595 : Valid 9748487 ⟨649083, 9748469, 12, 735⟩ :=
  by refine odd_advance (k := 8192) block594 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block596 : Valid 9764871 ⟨650081, 9764863, 14, 738⟩ :=
  by refine odd_advance (k := 8192) block595 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block597 : Valid 9781255 ⟨651087, 9781249, 12, 738⟩ :=
  by refine odd_advance (k := 8192) block596 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block598 : Valid 9797639 ⟨652113, 9797603, 52, 735⟩ :=
  by refine odd_advance (k := 8192) block597 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block599 : Valid 9814023 ⟨653128, 9813997, 26, 723⟩ :=
  by refine odd_advance (k := 8192) block598 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block600 : Valid 9830407 ⟨654169, 9830393, 16, 729⟩ :=
  by refine odd_advance (k := 8192) block599 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block601 : Valid 9846791 ⟨655159, 9846779, 36, 749⟩ :=
  by refine odd_advance (k := 8192) block600 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block602 : Valid 9863175 ⟨656180, 9863171, 22, 763⟩ :=
  by refine odd_advance (k := 8192) block601 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block603 : Valid 9879559 ⟨657175, 9879557, 36, 753⟩ :=
  by refine odd_advance (k := 8192) block602 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block604 : Valid 9895943 ⟨658197, 9895939, 50, 749⟩ :=
  by refine odd_advance (k := 8192) block603 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block605 : Valid 9912327 ⟨659196, 9912313, 2, 763⟩ :=
  by refine odd_advance (k := 8192) block604 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block606 : Valid 9928711 ⟨660195, 9928693, 14, 763⟩ :=
  by refine odd_advance (k := 8192) block605 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block607 : Valid 9945095 ⟨661226, 9945077, 6, 749⟩ :=
  by refine odd_advance (k := 8192) block606 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block608 : Valid 9961479 ⟨662225, 9961463, 4, 745⟩ :=
  by refine odd_advance (k := 8192) block607 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block609 : Valid 9977863 ⟨663238, 9977839, 20, 742⟩ :=
  by refine odd_advance (k := 8192) block608 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block610 : Valid 9994247 ⟨664227, 9994223, 4, 736⟩ :=
  by refine odd_advance (k := 8192) block609 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block611 : Valid 10010631 ⟨665236, 10010629, 36, 757⟩ :=
  by refine odd_advance (k := 8192) block610 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block612 : Valid 10027015 ⟨666269, 10027009, 30, 723⟩ :=
  by refine odd_advance (k := 8192) block611 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block613 : Valid 10043399 ⟨667291, 10043351, 4, 686⟩ :=
  by refine odd_advance (k := 8192) block612 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block614 : Valid 10059783 ⟨668322, 10059761, 4, 705⟩ :=
  by refine odd_advance (k := 8192) block613 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block615 : Valid 10076167 ⟨669331, 10076161, 2, 698⟩ :=
  by refine odd_advance (k := 8192) block614 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block616 : Valid 10092551 ⟨670352, 10092547, 8, 686⟩ :=
  by refine odd_advance (k := 8192) block615 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block617 : Valid 10108935 ⟨671367, 10108933, 6, 682⟩ :=
  by refine odd_advance (k := 8192) block616 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block618 : Valid 10125319 ⟨672389, 10125317, 10, 682⟩ :=
  by refine odd_advance (k := 8192) block617 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block619 : Valid 10141703 ⟨673401, 10141667, 36, 665⟩ :=
  by refine odd_advance (k := 8192) block618 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block620 : Valid 10158087 ⟨674424, 10158079, 2, 669⟩ :=
  by refine odd_advance (k := 8192) block619 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block621 : Valid 10174471 ⟨675423, 10174457, 4, 660⟩ :=
  by refine odd_advance (k := 8192) block620 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block622 : Valid 10190855 ⟨676426, 10190827, 8, 664⟩ :=
  by refine odd_advance (k := 8192) block621 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block623 : Valid 10207239 ⟨677425, 10207229, 28, 648⟩ :=
  by refine odd_advance (k := 8192) block622 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block624 : Valid 10223623 ⟨678427, 10223621, 4, 681⟩ :=
  by refine odd_advance (k := 8192) block623 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block625 : Valid 10240007 ⟨679460, 10239989, 16, 680⟩ :=
  by refine odd_advance (k := 8192) block624 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block626 : Valid 10256391 ⟨680469, 10256369, 16, 701⟩ :=
  by refine odd_advance (k := 8192) block625 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block627 : Valid 10272775 ⟨681497, 10272767, 4, 690⟩ :=
  by refine odd_advance (k := 8192) block626 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block628 : Valid 10289159 ⟨682512, 10289141, 12, 724⟩ :=
  by refine odd_advance (k := 8192) block627 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block629 : Valid 10305543 ⟨683511, 10305539, 18, 716⟩ :=
  by refine odd_advance (k := 8192) block628 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block630 : Valid 10321927 ⟨684517, 10321919, 18, 709⟩ :=
  by refine odd_advance (k := 8192) block629 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block631 : Valid 10338311 ⟨685552, 10338287, 18, 708⟩ :=
  by refine odd_advance (k := 8192) block630 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block632 : Valid 10354695 ⟨686546, 10354667, 10, 694⟩ :=
  by refine odd_advance (k := 8192) block631 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block633 : Valid 10371079 ⟨687583, 10371077, 18, 680⟩ :=
  by refine odd_advance (k := 8192) block632 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block634 : Valid 10387463 ⟨688587, 10387427, 30, 688⟩ :=
  by refine odd_advance (k := 8192) block633 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block635 : Valid 10403847 ⟨689631, 10403839, 8, 698⟩ :=
  by refine odd_advance (k := 8192) block634 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block636 : Valid 10420231 ⟨690645, 10420217, 34, 716⟩ :=
  by refine odd_advance (k := 8192) block635 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block637 : Valid 10436615 ⟨691663, 10436609, 6, 700⟩ :=
  by refine odd_advance (k := 8192) block636 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block638 : Valid 10452999 ⟨692668, 10452997, 24, 729⟩ :=
  by refine odd_advance (k := 8192) block637 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block639 : Valid 10469383 ⟨693706, 10469363, 42, 733⟩ :=
  by refine odd_advance (k := 8192) block638 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block640 : Valid 10485767 ⟨694715, 10485751, 20, 725⟩ :=
  by refine odd_advance (k := 8192) block639 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block641 : Valid 10502151 ⟨695741, 10502143, 12, 757⟩ :=
  by refine odd_advance (k := 8192) block640 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block642 : Valid 10518535 ⟨696755, 10518527, 4, 764⟩ :=
  by refine odd_advance (k := 8192) block641 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block643 : Valid 10534919 ⟨697748, 10534913, 10, 782⟩ :=
  by refine odd_advance (k := 8192) block642 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block644 : Valid 10551303 ⟨698782, 10551301, 38, 780⟩ :=
  by refine odd_advance (k := 8192) block643 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block645 : Valid 10567687 ⟨699809, 10567679, 6, 769⟩ :=
  by refine odd_advance (k := 8192) block644 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block646 : Valid 10584071 ⟨700801, 10584061, 32, 774⟩ :=
  by refine odd_advance (k := 8192) block645 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block647 : Valid 10600455 ⟨701814, 10600439, 28, 758⟩ :=
  by refine odd_advance (k := 8192) block646 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block648 : Valid 10616839 ⟨702825, 10616831, 40, 763⟩ :=
  by refine odd_advance (k := 8192) block647 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block649 : Valid 10633223 ⟨703836, 10633219, 26, 750⟩ :=
  by refine odd_advance (k := 8192) block648 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block650 : Valid 10649607 ⟨704868, 10649593, 12, 764⟩ :=
  by refine odd_advance (k := 8192) block649 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block651 : Valid 10665991 ⟨705867, 10665983, 4, 760⟩ :=
  by refine odd_advance (k := 8192) block650 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block652 : Valid 10682375 ⟨706918, 10682339, 22, 745⟩ :=
  by refine odd_advance (k := 8192) block651 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block653 : Valid 10698759 ⟨707937, 10698757, 26, 748⟩ :=
  by refine odd_advance (k := 8192) block652 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block654 : Valid 10715143 ⟨708965, 10715141, 4, 746⟩ :=
  by refine odd_advance (k := 8192) block653 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block655 : Valid 10731527 ⟨709966, 10731509, 10, 748⟩ :=
  by refine odd_advance (k := 8192) block654 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block656 : Valid 10747911 ⟨710975, 10747903, 14, 734⟩ :=
  by refine odd_advance (k := 8192) block655 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block657 : Valid 10764295 ⟨711975, 10764293, 82, 713⟩ :=
  by refine odd_advance (k := 8192) block656 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block658 : Valid 10780679 ⟨712974, 10780673, 12, 716⟩ :=
  by refine odd_advance (k := 8192) block657 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block659 : Valid 10797063 ⟨713970, 10797053, 10, 714⟩ :=
  by refine odd_advance (k := 8192) block658 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block660 : Valid 10813447 ⟨714997, 10813423, 20, 693⟩ :=
  by refine odd_advance (k := 8192) block659 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block661 : Valid 10829831 ⟨715980, 10829801, 30, 696⟩ :=
  by refine odd_advance (k := 8192) block660 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block662 : Valid 10846215 ⟨717018, 10846193, 34, 706⟩ :=
  by refine odd_advance (k := 8192) block661 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block663 : Valid 10862599 ⟨718038, 10862597, 6, 729⟩ :=
  by refine odd_advance (k := 8192) block662 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block664 : Valid 10878983 ⟨719035, 10878979, 18, 722⟩ :=
  by refine odd_advance (k := 8192) block663 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block665 : Valid 10895367 ⟨720039, 10895363, 4, 702⟩ :=
  by refine odd_advance (k := 8192) block664 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block666 : Valid 10911751 ⟨721069, 10911731, 34, 703⟩ :=
  by refine odd_advance (k := 8192) block665 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block667 : Valid 10928135 ⟨722087, 10928131, 30, 708⟩ :=
  by refine odd_advance (k := 8192) block666 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block668 : Valid 10944519 ⟨723103, 10944511, 2, 700⟩ :=
  by refine odd_advance (k := 8192) block667 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block669 : Valid 10960903 ⟨724116, 10960889, 18, 672⟩ :=
  by refine odd_advance (k := 8192) block668 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block670 : Valid 10977287 ⟨725123, 10977259, 8, 700⟩ :=
  by refine odd_advance (k := 8192) block669 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block671 : Valid 10993671 ⟨726127, 10993669, 32, 695⟩ :=
  by refine odd_advance (k := 8192) block670 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block672 : Valid 11010055 ⟨727127, 11010037, 8, 666⟩ :=
  by refine odd_advance (k := 8192) block671 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block673 : Valid 11026439 ⟨728125, 11026423, 26, 657⟩ :=
  by refine odd_advance (k := 8192) block672 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block674 : Valid 11042823 ⟨729130, 11042813, 6, 689⟩ :=
  by refine odd_advance (k := 8192) block673 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block675 : Valid 11059207 ⟨730170, 11059201, 14, 683⟩ :=
  by refine odd_advance (k := 8192) block674 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block676 : Valid 11075591 ⟨731185, 11075573, 6, 694⟩ :=
  by refine odd_advance (k := 8192) block675 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block677 : Valid 11091975 ⟨732204, 11091959, 12, 675⟩ :=
  by refine odd_advance (k := 8192) block676 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block678 : Valid 11108359 ⟨733216, 11108347, 6, 677⟩ :=
  by refine odd_advance (k := 8192) block677 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block679 : Valid 11124743 ⟨734213, 11124731, 4, 725⟩ :=
  by refine odd_advance (k := 8192) block678 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block680 : Valid 11141127 ⟨735202, 11141113, 2, 747⟩ :=
  by refine odd_advance (k := 8192) block679 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block681 : Valid 11157511 ⟨736234, 11157499, 6, 736⟩ :=
  by refine odd_advance (k := 8192) block680 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block682 : Valid 11173895 ⟨737254, 11173873, 14, 726⟩ :=
  by refine odd_advance (k := 8192) block681 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block683 : Valid 11190279 ⟨738274, 11190269, 18, 733⟩ :=
  by refine odd_advance (k := 8192) block682 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block684 : Valid 11206663 ⟨739283, 11206649, 22, 734⟩ :=
  by refine odd_advance (k := 8192) block683 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block685 : Valid 11223047 ⟨740276, 11223031, 24, 746⟩ :=
  by refine odd_advance (k := 8192) block684 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block686 : Valid 11239431 ⟨741276, 11239429, 2, 722⟩ :=
  by refine odd_advance (k := 8192) block685 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block687 : Valid 11255815 ⟨742309, 11255813, 22, 718⟩ :=
  by refine odd_advance (k := 8192) block686 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block688 : Valid 11272199 ⟨743287, 11272193, 12, 748⟩ :=
  by refine odd_advance (k := 8192) block687 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block689 : Valid 11288583 ⟨744299, 11288579, 12, 752⟩ :=
  by refine odd_advance (k := 8192) block688 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block690 : Valid 11304967 ⟨745299, 11304961, 2, 742⟩ :=
  by refine odd_advance (k := 8192) block689 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block691 : Valid 11321351 ⟨746316, 11321347, 18, 756⟩ :=
  by refine odd_advance (k := 8192) block690 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block692 : Valid 11337735 ⟨747322, 11337727, 26, 780⟩ :=
  by refine odd_advance (k := 8192) block691 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block693 : Valid 11354119 ⟨748328, 11354099, 18, 772⟩ :=
  by refine odd_advance (k := 8192) block692 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block694 : Valid 11370503 ⟨749316, 11370497, 48, 792⟩ :=
  by refine odd_advance (k := 8192) block693 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block695 : Valid 11386887 ⟨750331, 11386883, 6, 759⟩ :=
  by refine odd_advance (k := 8192) block694 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block696 : Valid 11403271 ⟨751332, 11403247, 26, 757⟩ :=
  by refine odd_advance (k := 8192) block695 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block697 : Valid 11419655 ⟨752342, 11419651, 18, 766⟩ :=
  by refine odd_advance (k := 8192) block696 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block698 : Valid 11436039 ⟨753326, 11436023, 10, 760⟩ :=
  by refine odd_advance (k := 8192) block697 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block699 : Valid 11452423 ⟨754334, 11452403, 16, 772⟩ :=
  by refine odd_advance (k := 8192) block698 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block700 : Valid 11468807 ⟨755375, 11468801, 4, 769⟩ :=
  by refine odd_advance (k := 8192) block699 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block701 : Valid 11485191 ⟨756374, 11485157, 6, 772⟩ :=
  by refine odd_advance (k := 8192) block700 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block702 : Valid 11501575 ⟨757391, 11501569, 12, 780⟩ :=
  by refine odd_advance (k := 8192) block701 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block703 : Valid 11517959 ⟨758371, 11517953, 4, 785⟩ :=
  by refine odd_advance (k := 8192) block702 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block704 : Valid 11534343 ⟨759400, 11534329, 20, 798⟩ :=
  by refine odd_advance (k := 8192) block703 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block705 : Valid 11550727 ⟨760434, 11550719, 6, 795⟩ :=
  by refine odd_advance (k := 8192) block704 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block706 : Valid 11567111 ⟨761444, 11567099, 22, 797⟩ :=
  by refine odd_advance (k := 8192) block705 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block707 : Valid 11583495 ⟨762447, 11583493, 30, 794⟩ :=
  by refine odd_advance (k := 8192) block706 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block708 : Valid 11599879 ⟨763448, 11599873, 6, 787⟩ :=
  by refine odd_advance (k := 8192) block707 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block709 : Valid 11616263 ⟨764502, 11616251, 4, 797⟩ :=
  by refine odd_advance (k := 8192) block708 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block710 : Valid 11632647 ⟨765517, 11632637, 4, 770⟩ :=
  by refine odd_advance (k := 8192) block709 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block711 : Valid 11649031 ⟨766490, 11649023, 10, 783⟩ :=
  by refine odd_advance (k := 8192) block710 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block712 : Valid 11665415 ⟨767513, 11665403, 12, 765⟩ :=
  by refine odd_advance (k := 8192) block711 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block713 : Valid 11681799 ⟨768488, 11681779, 2, 775⟩ :=
  by refine odd_advance (k := 8192) block712 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block714 : Valid 11698183 ⟨769516, 11698171, 54, 785⟩ :=
  by refine odd_advance (k := 8192) block713 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block715 : Valid 11714567 ⟨770518, 11714539, 8, 788⟩ :=
  by refine odd_advance (k := 8192) block714 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block716 : Valid 11730951 ⟨771517, 11730949, 18, 775⟩ :=
  by refine odd_advance (k := 8192) block715 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block717 : Valid 11747335 ⟨772529, 11747317, 20, 787⟩ :=
  by refine odd_advance (k := 8192) block716 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block718 : Valid 11763719 ⟨773527, 11763707, 16, 791⟩ :=
  by refine odd_advance (k := 8192) block717 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block719 : Valid 11780103 ⟨774522, 11780101, 20, 763⟩ :=
  by refine odd_advance (k := 8192) block718 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block720 : Valid 11796487 ⟨775548, 11796469, 2, 765⟩ :=
  by refine odd_advance (k := 8192) block719 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block721 : Valid 11812871 ⟨776558, 11812849, 30, 776⟩ :=
  by refine odd_advance (k := 8192) block720 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block722 : Valid 11829255 ⟨777578, 11829253, 26, 792⟩ :=
  by refine odd_advance (k := 8192) block721 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block723 : Valid 11845639 ⟨778538, 11845619, 10, 805⟩ :=
  by refine odd_advance (k := 8192) block722 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block724 : Valid 11862023 ⟨779562, 11862013, 6, 808⟩ :=
  by refine odd_advance (k := 8192) block723 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block725 : Valid 11878407 ⟨780581, 11878403, 16, 808⟩ :=
  by refine odd_advance (k := 8192) block724 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block726 : Valid 11894791 ⟨781574, 11894767, 8, 803⟩ :=
  by refine odd_advance (k := 8192) block725 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block727 : Valid 11911175 ⟨782591, 11911127, 6, 828⟩ :=
  by refine odd_advance (k := 8192) block726 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block728 : Valid 11927559 ⟨783617, 11927551, 18, 812⟩ :=
  by refine odd_advance (k := 8192) block727 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block729 : Valid 11943943 ⟨784612, 11943941, 12, 818⟩ :=
  by refine odd_advance (k := 8192) block728 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block730 : Valid 11960327 ⟨785646, 11960309, 12, 802⟩ :=
  by refine odd_advance (k := 8192) block729 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block731 : Valid 11976711 ⟨786639, 11976703, 6, 796⟩ :=
  by refine odd_advance (k := 8192) block730 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block732 : Valid 11993095 ⟨787642, 11993083, 6, 822⟩ :=
  by refine odd_advance (k := 8192) block731 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block733 : Valid 12009479 ⟨788621, 12009469, 26, 764⟩ :=
  by refine odd_advance (k := 8192) block732 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block734 : Valid 12025863 ⟨789634, 12025823, 10, 760⟩ :=
  by refine odd_advance (k := 8192) block733 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block735 : Valid 12042247 ⟨790634, 12042241, 44, 723⟩ :=
  by refine odd_advance (k := 8192) block734 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block736 : Valid 12058631 ⟨791651, 12058621, 12, 713⟩ :=
  by refine odd_advance (k := 8192) block735 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block737 : Valid 12075015 ⟨792660, 12075001, 12, 691⟩ :=
  by refine odd_advance (k := 8192) block736 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block738 : Valid 12091399 ⟨793649, 12091381, 2, 713⟩ :=
  by refine odd_advance (k := 8192) block737 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block739 : Valid 12107783 ⟨794639, 12107759, 10, 741⟩ :=
  by refine odd_advance (k := 8192) block738 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block740 : Valid 12124167 ⟨795652, 12124163, 6, 761⟩ :=
  by refine odd_advance (k := 8192) block739 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block741 : Valid 12140551 ⟨796654, 12140549, 6, 733⟩ :=
  by refine odd_advance (k := 8192) block740 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block742 : Valid 12156935 ⟨797671, 12156899, 52, 726⟩ :=
  by refine odd_advance (k := 8192) block741 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block743 : Valid 12173319 ⟨798663, 12173303, 4, 721⟩ :=
  by refine odd_advance (k := 8192) block742 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block744 : Valid 12189703 ⟨799657, 12189677, 30, 744⟩ :=
  by refine odd_advance (k := 8192) block743 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block745 : Valid 12206087 ⟨800645, 12206081, 24, 747⟩ :=
  by refine odd_advance (k := 8192) block744 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block746 : Valid 12222471 ⟨801663, 12222461, 28, 726⟩ :=
  by refine odd_advance (k := 8192) block745 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block747 : Valid 12238855 ⟨802684, 12238843, 44, 720⟩ :=
  by refine odd_advance (k := 8192) block746 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block748 : Valid 12255239 ⟨803670, 12255227, 48, 711⟩ :=
  by refine odd_advance (k := 8192) block747 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block749 : Valid 12271623 ⟨804683, 12271621, 8, 721⟩ :=
  by refine odd_advance (k := 8192) block748 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block750 : Valid 12288007 ⟨805679, 12287999, 6, 726⟩ :=
  by refine odd_advance (k := 8192) block749 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block751 : Valid 12304391 ⟨806701, 12304373, 10, 735⟩ :=
  by refine odd_advance (k := 8192) block750 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block752 : Valid 12320775 ⟨807738, 12320773, 20, 706⟩ :=
  by refine odd_advance (k := 8192) block751 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block753 : Valid 12337159 ⟨808715, 12337133, 24, 723⟩ :=
  by refine odd_advance (k := 8192) block752 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block754 : Valid 12353543 ⟨809704, 12353533, 12, 707⟩ :=
  by refine odd_advance (k := 8192) block753 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block755 : Valid 12369927 ⟨810772, 12369919, 32, 686⟩ :=
  by refine odd_advance (k := 8192) block754 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block756 : Valid 12386311 ⟨811761, 12386299, 6, 666⟩ :=
  by refine odd_advance (k := 8192) block755 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block757 : Valid 12402695 ⟨812762, 12402679, 12, 674⟩ :=
  by refine odd_advance (k := 8192) block756 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block758 : Valid 12419079 ⟨813782, 12419063, 42, 711⟩ :=
  by refine odd_advance (k := 8192) block757 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block759 : Valid 12435463 ⟨814785, 12435431, 10, 679⟩ :=
  by refine odd_advance (k := 8192) block758 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block760 : Valid 12451847 ⟨815781, 12451843, 2, 680⟩ :=
  by refine odd_advance (k := 8192) block759 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block761 : Valid 12468231 ⟨816778, 12468229, 2, 643⟩ :=
  by refine odd_advance (k := 8192) block760 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block762 : Valid 12484615 ⟨817804, 12484609, 6, 636⟩ :=
  by refine odd_advance (k := 8192) block761 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block763 : Valid 12500999 ⟨818755, 12500989, 12, 631⟩ :=
  by refine odd_advance (k := 8192) block762 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block764 : Valid 12517383 ⟨819767, 12517339, 20, 661⟩ :=
  by refine odd_advance (k := 8192) block763 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block765 : Valid 12533767 ⟨820782, 12533753, 16, 689⟩ :=
  by refine odd_advance (k := 8192) block764 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block766 : Valid 12550151 ⟨821758, 12550147, 24, 703⟩ :=
  by refine odd_advance (k := 8192) block765 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block767 : Valid 12566535 ⟨822737, 12566509, 36, 685⟩ :=
  by refine odd_advance (k := 8192) block766 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block768 : Valid 12582919 ⟨823749, 12582917, 24, 685⟩ :=
  by refine odd_advance (k := 8192) block767 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block769 : Valid 12599303 ⟨824752, 12599297, 66, 677⟩ :=
  by refine odd_advance (k := 8192) block768 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block770 : Valid 12615687 ⟨825768, 12615653, 30, 689⟩ :=
  by refine odd_advance (k := 8192) block769 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block771 : Valid 12632071 ⟨826787, 12632057, 6, 689⟩ :=
  by refine odd_advance (k := 8192) block770 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block772 : Valid 12648455 ⟨827785, 12648451, 12, 682⟩ :=
  by refine odd_advance (k := 8192) block771 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block773 : Valid 12664839 ⟨828769, 12664829, 22, 695⟩ :=
  by refine odd_advance (k := 8192) block772 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block774 : Valid 12681223 ⟨829785, 12681217, 8, 693⟩ :=
  by refine odd_advance (k := 8192) block773 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block775 : Valid 12697607 ⟨830773, 12697579, 36, 699⟩ :=
  by refine odd_advance (k := 8192) block774 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block776 : Valid 12713991 ⟨831786, 12713989, 30, 686⟩ :=
  by refine odd_advance (k := 8192) block775 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block777 : Valid 12730375 ⟨832798, 12730363, 14, 697⟩ :=
  by refine odd_advance (k := 8192) block776 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block778 : Valid 12746759 ⟨833831, 12746737, 26, 646⟩ :=
  by refine odd_advance (k := 8192) block777 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block779 : Valid 12763143 ⟨834839, 12763133, 10, 636⟩ :=
  by refine odd_advance (k := 8192) block778 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block780 : Valid 12779527 ⟨835854, 12779483, 34, 616⟩ :=
  by refine odd_advance (k := 8192) block779 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block781 : Valid 12795911 ⟨836832, 12795907, 30, 597⟩ :=
  by refine odd_advance (k := 8192) block780 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block782 : Valid 12812295 ⟨837842, 12812291, 48, 575⟩ :=
  by refine odd_advance (k := 8192) block781 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block783 : Valid 12828679 ⟨838844, 12828661, 12, 581⟩ :=
  by refine odd_advance (k := 8192) block782 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block784 : Valid 12845063 ⟨839844, 12845033, 46, 592⟩ :=
  by refine odd_advance (k := 8192) block783 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block785 : Valid 12861447 ⟨840866, 12861427, 6, 614⟩ :=
  by refine odd_advance (k := 8192) block784 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block786 : Valid 12877831 ⟨841863, 12877807, 50, 624⟩ :=
  by refine odd_advance (k := 8192) block785 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block787 : Valid 12894215 ⟨842860, 12894197, 10, 628⟩ :=
  by refine odd_advance (k := 8192) block786 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block788 : Valid 12910599 ⟨843827, 12910591, 14, 634⟩ :=
  by refine odd_advance (k := 8192) block787 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block789 : Valid 12926983 ⟨844809, 12926981, 24, 646⟩ :=
  by refine odd_advance (k := 8192) block788 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block790 : Valid 12943367 ⟨845799, 12943327, 30, 671⟩ :=
  by refine odd_advance (k := 8192) block789 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block791 : Valid 12959751 ⟨846797, 12959677, 8, 672⟩ :=
  by refine odd_advance (k := 8192) block790 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block792 : Valid 12976135 ⟨847798, 12976121, 12, 686⟩ :=
  by refine odd_advance (k := 8192) block791 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block793 : Valid 12992519 ⟨848776, 12992501, 12, 670⟩ :=
  by refine odd_advance (k := 8192) block792 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block794 : Valid 13008903 ⟨849801, 13008883, 2, 667⟩ :=
  by refine odd_advance (k := 8192) block793 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block795 : Valid 13025287 ⟨850803, 13025267, 36, 700⟩ :=
  by refine odd_advance (k := 8192) block794 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block796 : Valid 13041671 ⟨851787, 13041661, 14, 684⟩ :=
  by refine odd_advance (k := 8192) block795 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block797 : Valid 13058055 ⟨852776, 13058029, 18, 688⟩ :=
  by refine odd_advance (k := 8192) block796 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block798 : Valid 13074439 ⟨853752, 13074433, 6, 671⟩ :=
  by refine odd_advance (k := 8192) block797 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block799 : Valid 13090823 ⟨854734, 13090793, 22, 676⟩ :=
  by refine odd_advance (k := 8192) block798 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block800 : Valid 13107207 ⟨855731, 13107197, 6, 648⟩ :=
  by refine odd_advance (k := 8192) block799 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block801 : Valid 13123591 ⟨856716, 13123589, 12, 630⟩ :=
  by refine odd_advance (k := 8192) block800 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block802 : Valid 13139975 ⟨857729, 13139947, 6, 621⟩ :=
  by refine odd_advance (k := 8192) block801 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block803 : Valid 13156359 ⟨858720, 13156357, 20, 607⟩ :=
  by refine odd_advance (k := 8192) block802 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block804 : Valid 13172743 ⟨859708, 13172729, 12, 628⟩ :=
  by refine odd_advance (k := 8192) block803 ?_ ?_ ?_ ?_ <;> decide +kernel

lemma block805 : Valid 13177479 ⟨860001, 13177477, 20, 630⟩ :=
  by refine odd_advance (k := 2368) block804 ?_ ?_ ?_ ?_ <;> decide +kernel

end
end
end OMA.PrimeGap

theorem OMA.solution : OMA.R_OeisA92243_conjecture4_R1.H1 := by
  intro M hM
  have hs : OeisA92243.a 860001 = 630 := OMA.PrimeGap.block805.2.2.2.2
  exact ⟨860001, by omega, by decide, by omega⟩
