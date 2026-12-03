import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H2_R1

-- Step Green93.green_93.variants.bskk_small.R1.H2.R1.H1
-- Credit: @deepujain

open Finset Filter
open scoped Topology

private noncomputable def fourierMean (M : ℕ) (z : ℂ) : ℂ :=
  (∑ j ∈ range (M + 1), z ^ j) / ((M + 1 : ℕ) : ℂ)

/-- The first two powers differ, so their convex combination lies in the open unit ball. -/
private lemma norm_fourierMean_lt {M : ℕ} (hM : 1 ≤ M) {z : ℂ}
    (hz : ‖z‖ = 1) (hne : z ≠ 1) : ‖fourierMean M z‖ < 1 := by
  have hc : (0 : ℝ) < (M + 1 : ℕ) := by positivity
  let w : ℝ := ((M + 1 : ℕ) : ℝ)⁻¹
  have hw : 0 < w := inv_pos.mpr hc
  have hsum : ∑ _j ∈ range (M + 1), w = 1 := by
    simp [w, nsmul_eq_mul, show (M : ℝ) + 1 ≠ 0 by positivity]
  have hconv := norm_sum_lt_of_strictConvexSpace (t := range (M + 1))
    (w := fun _ => w) (z := fun j => z ^ j) (r := 1)
    (fun _ _ => hw.le) hsum (i := 0) (j := 1)
    (by simp) (by simp; omega) (by simpa using hne.symm)
    hw.ne' hw.ne' (fun j _ => by simp [norm_pow, hz])
  rw [← Finset.smul_sum] at hconv
  simpa [fourierMean, RCLike.real_smul_eq_coe_mul,
    w, div_eq_inv_mul] using hconv

private noncomputable def zeta210 : ℂ :=
  Complex.exp (Complex.I * ((Real.pi / 105 : ℝ) : ℂ))

private lemma zeta210_primitive : IsPrimitiveRoot zeta210 210 := by
  have h : Complex.I * ((Real.pi / 105 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I / 210 := by
    push_cast
    ring
  unfold zeta210
  rw [h]
  exact Complex.isPrimitiveRoot_exp 210 (by decide)

private lemma norm_zeta210 : ‖zeta210‖ = 1 := by
  simp [zeta210, Complex.norm_exp]

/-- A nonzero frequency in a block cannot be a multiple of the full period. -/
private lemma frequency_ne_one {Q R k l : ℕ} (hQR : Q * R = 210)
    (hk : k ∈ range Q) (hk0 : k ≠ 0) : zeta210 ^ (k * R + l * Q) ≠ 1 := by
  intro h
  have hc : Q.Coprime R := Nat.coprime_of_squarefree_mul (by rw [hQR]; decide +kernel)
  have hd : Q ∣ k * R + l * Q :=
    dvd_trans (hQR ▸ dvd_mul_right Q R) ((zeta210_primitive.pow_eq_one_iff_dvd _).mp h)
  have hd' : Q ∣ k * R := (Nat.dvd_add_iff_left (dvd_mul_left Q l)).mpr hd
  exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) (mem_range.mp hk))
    (hc.dvd_of_dvd_mul_right hd')

private lemma frequency_limit (M : ℕ) (hM : 1 ≤ M) (e : ℕ) :
    Tendsto (fun s : ℕ => ‖fourierMean M (zeta210 ^ e)‖ ^ s) atTop
      (𝓝 (if zeta210 ^ e = 1 then 1 else 0)) := by
  classical
  by_cases h : zeta210 ^ e = 1
  · have hm : fourierMean M 1 = 1 := by
      simp [fourierMean, Nat.cast_add_one_ne_zero]
    simp [h, hm]
  · simpa [h] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (norm_fourierMean_lt hM (by simp [norm_pow, norm_zeta210]) h)

private lemma block_eventually (M : ℕ) (hM : 1 ≤ M) (Q R l : ℕ)
    (hQR : Q * R = 210) (hQ : 1 < Q) :
    ∀ᶠ s : ℕ in atTop, ∑ k ∈ range Q, ‖fourierMean M (zeta210 ^ (k * R + l * Q))‖ ^ s <
      (Q : ℝ) ^ (1 - 1 / 2 : ℝ) := by
  classical
  let L (k : ℕ) : ℝ := if zeta210 ^ (k * R + l * Q) = 1 then 1 else 0
  have hlim : Tendsto (fun s : ℕ =>
      ∑ k ∈ range Q, ‖fourierMean M (zeta210 ^ (k * R + l * Q))‖ ^ s)
      atTop (𝓝 (∑ k ∈ range Q, L k)) :=
    tendsto_finsetSum _ fun k _ => frequency_limit M hM _
  have hmass : ∑ k ∈ range Q, L k ≤ 1 := calc
    ∑ k ∈ range Q, L k ≤ ∑ k ∈ range Q, (if k = 0 then (1 : ℝ) else 0) := by
      apply sum_le_sum
      intro k hk
      by_cases h : k = 0
      · simp [L, h]
        split <;> norm_num
      · simp [L, h, frequency_ne_one hQR hk h]
    _ ≤ 1 := by simp [show 0 < Q by omega]
  exact hlim.eventually_lt_const (hmass.trans_lt (Real.one_lt_rpow (by exact_mod_cast hQ) (by norm_num)))

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H2_R1.H1 := by
  classical
  intro M hM _
  have hall : ∀ᶠ s : ℕ in atTop, ∀ q r l : Fin 211,
      q.val * r.val = 210 → 1 < q.val →
      ∑ k ∈ range q.val, ‖fourierMean M (zeta210 ^ (k * r.val + l.val * q.val))‖ ^ s <
        (q.val : ℝ) ^ (1 - 1 / 2 : ℝ) := by
    refine eventually_all.mpr fun q => eventually_all.mpr fun r => eventually_all.mpr fun l => ?_
    by_cases h : q.val * r.val = 210 ∧ 1 < q.val
    · filter_upwards [block_eventually M hM q.val r.val l.val h.1 h.2] with s hs
      exact fun _ _ => hs
    · exact .of_forall fun _ hqr hq => (h ⟨hqr, hq⟩).elim
  obtain ⟨s, hs, hblocks⟩ := ((eventually_ge_atTop 2).and hall).exists
  refine ⟨s, by omega, 1 / 2, le_rfl, ?_, ?_⟩
  · have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  · intro Q R l hQR hQ hl
    have hq : Q ≤ 210 := Nat.le_of_dvd (by decide) ⟨R, hQR.symm⟩
    have hr : R ≤ 210 := Nat.le_of_dvd (by decide) ⟨Q, by simpa [Nat.mul_comm] using hQR.symm⟩
    exact hblocks ⟨Q, by omega⟩ ⟨R, by omega⟩ ⟨l, by omega⟩ hQR hQ
