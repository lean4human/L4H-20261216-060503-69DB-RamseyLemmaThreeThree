import Target
import Mathlib.Topology.Sion
import Mathlib.Tactic

open Finset

theorem ramsey_weight_eq {N : ℕ} (p : Fin N → ℝ) (V : Fin N → Prop) [DecidablePred V] :
    ramseyWeightOf p V = ∑ z, if V z then p z else 0 := by
  classical
  rw [ramseyWeightOf, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => by congr

theorem ramsey_ball_pair {N : ℕ} {T : Fin N → Fin N → Prop} (hT : ramseyIsTournament T)
    (χ : Fin N → Fin N → ℝ) (s : Fin N → ℝ) (y : Fin N)
    (hχ : ∀ x z, χ x z = by classical exact if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0)
    (hs : ∀ z, s z = by classical exact if T y z then 1 else -1) (x z : Fin N) :
    (1 + s x * s z) / 2 - (if x = z then 1 else 0) ≤ χ x z + χ z x := by
  classical
  rw [hχ, hχ, hs, hs]
  by_cases hxz : x = z
  · subst hxz
    by_cases h1 : T y x <;> by_cases h2 : T x x <;> simp [h1, h2]
  · have h := hT.2 x z hxz
    by_cases h1 : T y x <;> by_cases h2 : T y z <;> by_cases h3 : T x z <;>
      by_cases h4 : T z x <;> simp_all

theorem ramsey_two_one : ramseyLemmaTwoOne := by
  classical
  intro N T hT L hL p hp hcap y ρ hρ
  obtain ⟨χ, hχ⟩ : ∃ χ : Fin N → Fin N → ℝ, ∀ x z, χ x z =
    if (T x z ∧ ¬ T y z) ∨ (T y z ∧ ¬ T x z) then 1 else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin N → ℝ, ∀ z, s z = if T y z then 1 else -1 := ⟨_, fun _ => rfl⟩
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hχ0 : ∀ x z, 0 ≤ χ x z := fun x z => by
    rw [hχ]
    split_ifs <;> norm_num
  obtain ⟨B, hB⟩ : ∃ B, B = ramseyBall T p y ρ := ⟨_, rfl⟩
  rw [← hB]
  have hdist : ∀ x ∈ B, ∑ z ∈ B, p z * χ x z ≤ ρ := by
    intro x hx
    have hx' : ramseyDistance T p x y ≤ ρ := by
      rw [hB] at hx
      simpa [ramseyBall] using hx
    refine le_trans ?_ hx'
    have e : ramseyDistance T p x y = ∑ z, p z * χ x z := by
      simp only [ramseyDistance, ramseyWeightOf, hχ, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by congr
    rw [e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun z _ _ => mul_nonneg (hp0 z) (hχ0 x z)
  obtain ⟨W, hW⟩ : ∃ W, W = B.sum p := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg fun z _ => hp0 z
  have hS : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z ≤ ρ * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have h := mul_le_mul_of_nonneg_left (hdist x hx) (hp0 x)
    rw [Finset.mul_sum] at h
    calc ∑ z ∈ B, p x * p z * χ x z = ∑ z ∈ B, p x * (p z * χ x z) :=
          Finset.sum_congr rfl fun z _ => by ring
      _ ≤ p x * ρ := h
      _ = ρ * p x := by ring
  have hswap : ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x = ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by ring
  have hlow : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) ≤
      ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) := by
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 x) (hp0 z))
    exact ramsey_ball_pair hT χ s y (fun x z => by rw [hχ]) (fun z => by rw [hs]) x z
  have hright : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) ≤ 2 * (ρ * W) := by
    have e : ∑ x ∈ B, ∑ z ∈ B, p x * p z * (χ x z + χ z x) =
        ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ x z + ∑ x ∈ B, ∑ z ∈ B, p x * p z * χ z x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e, hswap]
    linarith
  have hleft : ∑ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
      (W ^ 2 + (∑ x ∈ B, p x * s x) ^ 2) / 2 - ∑ x ∈ B, p x ^ 2 := by
    have e1 : ∀ x ∈ B, ∑ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
        p x * W / 2 + p x * s x * (∑ z ∈ B, p z * s z) / 2 - p x ^ 2 := by
      intro x hx
      have e2 : ∀ z ∈ B, p x * p z * ((1 + s x * s z) / 2 - (if x = z then 1 else 0)) =
          p x / 2 * p z + p x * s x / 2 * (p z * s z) - (if x = z then p x * p z else 0) := by
        intro z _
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left hx, ← hW]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, ← hW]
    ring
  have hsq : ∑ x ∈ B, p x ^ 2 ≤ 1 / L * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hcap x) (hp0 x)
  have hfin : W ^ 2 / 2 ≤ W * (2 * ρ + 1 / L) := by
    have := sq_nonneg (∑ x ∈ B, p x * s x)
    nlinarith [hlow, hright, hleft, hsq]
  have e3 : 2 / L = 2 * (1 / L) := by ring
  have hL' : 0 < 1 / L := by positivity
  rcases hW0.eq_or_lt with h | h
  · rw [← h, e3]
    positivity
  · rw [e3]
    nlinarith

theorem ramsey_score_eq {N : ℕ} (T : Fin N → Fin N → Prop) [DecidableRel T]
    (p : Fin N → ℝ) (x : Fin N) :
    ramseyScore T p x = ∑ z, ((if T x z then 1 else 0) - (if T z x then 1 else 0)) * p z := by
  rw [ramseyScore, ramsey_weight_eq, ramsey_weight_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

theorem ramsey_skew {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ x y, M x y = -M y x)
    (p : Fin N → ℝ) : ∑ x, p x * ∑ y, M x y * p y = 0 := by
  have h : ∑ x, p x * ∑ y, M x y * p y = -∑ x, p x * ∑ y, M x y * p y := by
    calc ∑ x, p x * ∑ y, M x y * p y = ∑ x, ∑ y, p x * (M x y * p y) :=
          Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ y, ∑ x, p x * (M x y * p y) := Finset.sum_comm
      _ = ∑ y, -(p y * ∑ x, M y x * p x) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hM x y]
          ring
      _ = -∑ x, p x * ∑ y, M x y * p y := Finset.sum_neg_distrib _
  linarith

theorem ramsey_saddle {N : ℕ} (M : Fin N → Fin N → ℝ) (hM : ∀ x y, M x y = -M y x)
    (S : Set (Fin N → ℝ)) (hne : S.Nonempty) (hc : IsCompact S) (hv : Convex ℝ S) :
    ∃ p ∈ S, ∀ q ∈ S, ∑ x, q x * ∑ y, M x y * p y ≤ 0 := by
  obtain ⟨g, hg⟩ : ∃ g : (Fin N → ℝ) → (Fin N → ℝ) → ℝ,
      ∀ p q, g p q = ∑ x, q x * ∑ y, M x y * p y := ⟨_, fun _ _ => rfl⟩
  have hcp : ∀ q, Continuous fun p => g p q := fun q => by
    simp only [hg]
    fun_prop
  have hcq : ∀ p, Continuous fun q => g p q := fun p => by
    simp only [hg]
    fun_prop
  have haddp : ∀ a b : ℝ, ∀ p p' q, g (a • p + b • p') q = a * g p q + b * g p' q := by
    intro a b p p' q
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have haddq : ∀ a b : ℝ, ∀ p q q', g p (a • q + b • q') = a * g p q + b * g p q' := by
    intro a b p q q'
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hqc : ∀ q ∈ S, QuasiconvexOn ℝ S fun p => g p q := fun q _ =>
    ConvexOn.quasiconvexOn ⟨hv, fun p _ p' _ a b _ _ _ => by
      simp only [smul_eq_mul]
      exact (haddp a b p p' q).le⟩
  have hqv : ∀ p ∈ S, QuasiconcaveOn ℝ S fun q => g p q := fun p _ =>
    ConcaveOn.quasiconcaveOn ⟨hv, fun q _ q' _ a b _ _ _ => by
      simp only [smul_eq_mul]
      exact (haddq a b p q q').ge⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Sion.exists_isSaddlePointOn hne hv hc
    (fun q _ => (hcp q).lowerSemicontinuous.lowerSemicontinuousOn S) hqc hv hne hc
    (fun p _ => (hcq p).upperSemicontinuous.upperSemicontinuousOn S) hqv
  refine ⟨a, ha, fun q hq => ?_⟩
  have h := hab b hb q hq
  have h0 : g b b = 0 := by
    rw [hg]
    exact ramsey_skew M hM b
  rw [← hg]
  exact h.trans h0.le

theorem ramsey_two_four : ramseyLemmaTwoFour := by
  classical
  intro N T hT f hf L hL hLf
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin N → ℝ), ∀ p, p ∈ S ↔
      (∀ z, 0 ≤ p z) ∧ (∀ z, L * p z ≤ f z) ∧ ∑ z, p z = 1 := ⟨{p | _}, fun _ => Iff.rfl⟩
  have hF : 0 < ∑ z, f z := hL.trans_le hLf
  have hne : S.Nonempty := by
    refine ⟨fun z => f z / ∑ w, f w, (hS _).2 ⟨fun z => div_nonneg (hf z).1 hF.le, fun z => ?_, ?_⟩⟩
    · rw [← mul_div_assoc, div_le_iff₀ hF, mul_comm]
      exact mul_le_mul_of_nonneg_left hLf (hf z).1
    · rw [← Finset.sum_div, div_self hF.ne']
  have hv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    rw [hS] at hp hq ⊢
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hp.1 z)) (mul_nonneg hb (hq.1 z))
    · have h1 := mul_le_mul_of_nonneg_left (hp.2.1 z) ha
      have h2 := mul_le_mul_of_nonneg_left (hq.2.1 z) hb
      calc L * (a • p + b • q) z = a * (L * p z) + b * (L * q z) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ ≤ a * f z + b * f z := add_le_add h1 h2
        _ = f z := by rw [← add_mul, hab, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2.2, hq.2.2]
      linarith
  have hle1 : ∀ p ∈ S, ∀ z, p z ≤ 1 := by
    intro p hp z
    rw [hS] at hp
    rw [← hp.2.2]
    exact Finset.single_le_sum (fun w _ => hp.1 w) (Finset.mem_univ z)
  have hc : IsCompact S := by
    refine (isCompact_univ_pi fun _ : Fin N => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun p hp z _ => ⟨((hS p).1 hp).1 z, hle1 p hp z⟩
    have e : S = (⋂ z, {p | 0 ≤ p z}) ∩ ((⋂ z, {p | L * p z ≤ f z}) ∩ {p | ∑ z, p z = 1}) := by
      ext p
      simp [hS]
    rw [e]
    refine (isClosed_iInter fun z => isClosed_le continuous_const (continuous_apply z)).inter
      ((isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_eq (by fun_prop) continuous_const))
  obtain ⟨p, hp, hpq⟩ := ramsey_saddle
    (fun x y => (if T x y then (1 : ℝ) else 0) - (if T y x then 1 else 0))
    (fun x y => by ring) S hne hc hv
  have hp' := (hS p).1 hp
  refine ⟨p, ⟨fun z => ⟨hp'.1 z, hle1 p hp z⟩, hp'.2.2⟩, hp'.2.1, fun x y hx hy => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  simp only [← ramsey_score_eq] at hpq
  have h0 : ∑ z, p z * ramseyScore T p z = 0 := by
    simp only [ramsey_score_eq]
    exact ramsey_skew _ (fun x y => by ring) p
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε ≤ p x ∧ L * (p y + ε) ≤ f y := by
    refine ⟨min (p x) ((f y - L * p y) / L), lt_min hx (div_pos (sub_pos.2 hy) hL),
      min_le_left _ _, ?_⟩
    have h := mul_le_mul_of_nonneg_left (min_le_right (p x) ((f y - L * p y) / L)) hL.le
    rw [mul_div_cancel₀ _ hL.ne'] at h
    rw [mul_add]
    linarith
  obtain ⟨q, hq⟩ : ∃ q : Fin N → ℝ, ∀ z, q z =
      p z - (if z = x then ε else 0) + (if z = y then ε else 0) := ⟨_, fun _ => rfl⟩
  have hqS : q ∈ S := by
    refine (hS q).2 ⟨fun z => ?_, fun z => ?_, ?_⟩
    · rw [hq]
      have := hp'.1 z
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hxy
      · rw [h1]
        linarith
      · linarith
      · linarith
    · rw [hq]
      have := hp'.2.1 z
      split_ifs with h1 h2 h2
      · exact absurd (h1.symm.trans h2) hxy
      · nlinarith
      · rw [h2]
        linarith
      · linarith
    · simp only [hq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [hp'.2.2]
  have h := hpq q hqS
  have e : ∑ z, q z * ramseyScore T p z = ε * (ramseyScore T p y - ramseyScore T p x) := by
    have e1 : ∀ z, q z * ramseyScore T p z = p z * ramseyScore T p z -
        (if z = x then ε * ramseyScore T p z else 0) +
        (if z = y then ε * ramseyScore T p z else 0) := by
      intro z
      rw [hq]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_add_distrib, Finset.sum_sub_distrib, h0]
    simp
    ring
  rw [e] at h
  by_contra hlt
  push Not at hlt
  have := mul_pos hε (sub_pos.2 hlt)
  linarith

theorem ramsey_greedy {ι : Type*} [DecidableEq ι] (s : ι → ℕ) (R : ι → ι → Prop)
    (hsymm : ∀ a b, R a b → R b a) (hrefl : ∀ a, R a a) (X : Finset ι) :
    ∃ K ⊆ X, (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ R a b) ∧
      ∀ k ∈ X, ∃ l ∈ K, s k ≤ s l ∧ R k l := by
  refine Finset.induction_on_min_value s X ⟨∅, Finset.Subset.refl _, by simp, by simp⟩ ?_
  · intro a X _ hmin ih
    obtain ⟨K, hKX, hK, hcov⟩ := ih
    by_cases h : ∃ l ∈ K, R a l
    · obtain ⟨l, hl, hal⟩ := h
      refine ⟨K, hKX.trans (Finset.subset_insert _ _), hK, fun k hk => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact ⟨l, hl, hmin l (hKX hl), hal⟩
      · exact hcov k hk
    · refine ⟨insert a K, Finset.insert_subset_insert a hKX, ?_, fun k hk => ?_⟩
      · intro b hb c hc hbc hR
        rcases Finset.mem_insert.1 hb with rfl | hb' <;> rcases Finset.mem_insert.1 hc with rfl | hc'
        · exact hbc rfl
        · exact h ⟨c, hc', hR⟩
        · exact h ⟨b, hb', hsymm _ _ hR⟩
        · exact hK b hb' c hc' hbc hR
      · rcases Finset.mem_insert.1 hk with rfl | hk
        · exact ⟨k, Finset.mem_insert_self _ _, le_rfl, hrefl k⟩
        · obtain ⟨l, hl, h1⟩ := hcov k hk
          exact ⟨l, Finset.mem_insert_of_mem hl, h1⟩

theorem ramsey_weight_mono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) {V W : Fin N → Prop}
    (h : ∀ z, V z → W z) : ramseyWeightOf p V ≤ ramseyWeightOf p W := by
  classical
  rw [ramseyWeightOf, ramseyWeightOf]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hp z
  rw [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, h z hz.2⟩

theorem ramsey_weight_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ z, 0 ≤ p z) (V : Fin N → Prop) :
    0 ≤ ramseyWeightOf p V := by
  classical
  rw [ramseyWeightOf]
  exact Finset.sum_nonneg fun z _ => hp z

theorem ramsey_dist_self {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x : Fin N) :
    ramseyDistance T p x x = 0 := by
  classical
  rw [ramseyDistance, ramsey_weight_eq]
  simp

theorem ramsey_dist_comm {N : ℕ} (T : Fin N → Fin N → Prop) (p : Fin N → ℝ) (x y : Fin N) :
    ramseyDistance T p x y = ramseyDistance T p y x := by
  rw [ramseyDistance, ramseyDistance]
  congr 1
  funext z
  exact propext or_comm

theorem ramsey_dist_triangle {N : ℕ} (T : Fin N → Fin N → Prop) {p : Fin N → ℝ}
    (hp : ∀ z, 0 ≤ p z) (x y w : Fin N) :
    ramseyDistance T p x y ≤ ramseyDistance T p x w + ramseyDistance T p w y := by
  classical
  rw [ramseyDistance, ramseyDistance, ramseyDistance, ramsey_weight_eq, ramsey_weight_eq,
    ramsey_weight_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  have := hp z
  by_cases h1 : T x z <;> by_cases h2 : T y z <;> by_cases h3 : T w z <;> simp [h1, h2, h3, this]

theorem ramsey_mem_ball {N : ℕ} {T : Fin N → Fin N → Prop} {p : Fin N → ℝ} {y x : Fin N}
    {r : ℝ} : x ∈ ramseyBall T p y r ↔ ramseyDistance T p x y ≤ r := by
  classical
  rw [ramseyBall]
  simp

theorem ramsey_three_two : ramseyLemmaThreeTwo := by
  classical
  intro N T hT h hh p hp hcap
  have hp0 : ∀ z, 0 ≤ p z := fun z => (hp.1 z).1
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 12 * (h : ℝ) := ⟨_, rfl⟩
  rw [← hL] at hcap ⊢
  have hL0 : 0 < L := by rw [hL]; positivity
  suffices H : ∀ k ≤ h, ∃ S : Finset (Fin N), S.card = k ∧ (∀ z ∈ S, 0 < p z) ∧
      ramseyScattered T p L S from H h le_rfl
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, rfl, by simp, fun y t => by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, hSk, hSp, hS⟩ := ih (by omega)
    obtain ⟨B, hB⟩ : ∃ B : Fin N × ℕ → Finset (Fin N),
        ∀ a, B a = ramseyBall T p a.1 ((a.2 : ℝ) / L) := ⟨_, fun _ => rfl⟩
    obtain ⟨X, hX⟩ : ∃ X : Finset (Fin N × ℕ), ∀ a, a ∈ X ↔ (S ∩ B a).card = a.2 + 1 := by
      refine ⟨(Finset.univ ×ˢ Finset.range k).filter fun a => (S ∩ B a).card = a.2 + 1,
        fun a => ?_⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨fun h => h.2, fun h => ⟨⟨Finset.mem_univ _, ?_⟩, h⟩⟩
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S) (s₂ := B a))
      omega
    have hself : ∀ a : Fin N × ℕ, a.1 ∈ B a := fun a => by
      rw [hB, ramsey_mem_ball, ramsey_dist_self]
      positivity
    obtain ⟨K, hKX, hK, hcov⟩ := ramsey_greedy (fun a : Fin N × ℕ => a.2)
      (fun a b => ∃ w, w ∈ B a ∧ w ∈ B b) (fun a b ⟨w, h1, h2⟩ => ⟨w, h2, h1⟩)
      (fun a => ⟨a.1, hself a, hself a⟩) X
    have hcount : ∑ a ∈ K, (a.2 + 1) ≤ k := by
      rw [← hSk]
      calc ∑ a ∈ K, (a.2 + 1) = ∑ a ∈ K, (S ∩ B a).card :=
            Finset.sum_congr rfl fun a ha => ((hX a).1 (hKX ha)).symm
        _ = (K.biUnion fun a => S ∩ B a).card := by
            rw [Finset.card_biUnion]
            intro a ha b hb hab
            refine Finset.disjoint_left.2 fun w hw1 hw2 => ?_
            exact hK a ha b hb hab ⟨w, (Finset.mem_inter.1 hw1).2, (Finset.mem_inter.1 hw2).2⟩
        _ ≤ S.card := Finset.card_le_card fun w hw => by
            obtain ⟨a, _, hw⟩ := Finset.mem_biUnion.1 hw
            exact (Finset.mem_inter.1 hw).1
    obtain ⟨z, hz, hzX⟩ : ∃ z, 0 < p z ∧ ∀ a ∈ X, z ∉ B a := by
      by_contra hcon
      push Not at hcon
      have hball : ∀ a : Fin N × ℕ, ∑ z, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L))
          then p z else 0) ≤ 12 / L * ((a.2 + 1 : ℕ) : ℝ) := by
        intro a
        have h1 := ramsey_two_one N T hT L hL0 p hp hcap a.1 (3 * ((a.2 : ℝ) / L)) (by positivity)
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        refine h1.trans ?_
        have e : 12 / L * ((a.2 + 1 : ℕ) : ℝ) =
            4 * (3 * ((a.2 : ℝ) / L)) + 2 / L + 10 * (1 / L) := by
          push_cast
          ring
        rw [e]
        have : 0 < 1 / L := by positivity
        linarith
      have h1 : (1 : ℝ) ≤ 12 / L * k := by
        calc (1 : ℝ) = ∑ z, p z := hp.2.symm
          _ ≤ ∑ z, ∑ a ∈ K, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) := by
              refine Finset.sum_le_sum fun z _ => ?_
              have hnn : ∀ a ∈ K, 0 ≤ (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L))
                  then p z else 0) := fun a _ => by
                split_ifs
                · exact hp0 z
                · exact le_rfl
              rcases (hp0 z).eq_or_lt with h0 | h0
              · rw [← h0] at hnn ⊢
                exact Finset.sum_nonneg hnn
              · obtain ⟨b, hb, hzb⟩ := hcon z h0
                obtain ⟨a, ha, hba, w, hwb, hwa⟩ := hcov b hb
                have hza : z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) := by
                  rw [hB, ramsey_mem_ball] at hzb hwb hwa
                  rw [ramsey_mem_ball]
                  have t1 := ramsey_dist_triangle T hp0 z a.1 w
                  have t2 := ramsey_dist_triangle T hp0 z w b.1
                  rw [ramsey_dist_comm T p b.1 w] at t2
                  have hba' : (b.2 : ℝ) / L ≤ (a.2 : ℝ) / L :=
                    div_le_div_of_nonneg_right (by exact_mod_cast hba) hL0.le
                  linarith
                calc p z = (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) :=
                      (ite_eq_left hza).symm
                  _ ≤ _ := Finset.single_le_sum hnn ha
          _ = ∑ a ∈ K, ∑ z, (if z ∈ ramseyBall T p a.1 (3 * ((a.2 : ℝ) / L)) then p z else 0) :=
              Finset.sum_comm
          _ ≤ ∑ a ∈ K, 12 / L * ((a.2 + 1 : ℕ) : ℝ) := Finset.sum_le_sum fun a _ => hball a
          _ = 12 / L * ((∑ a ∈ K, (a.2 + 1) : ℕ) : ℝ) := by
              rw [← Finset.mul_sum, Nat.cast_sum]
          _ ≤ 12 / L * k := by
              refine mul_le_mul_of_nonneg_left (by exact_mod_cast hcount) (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hL0, hL] at h1
      have h2 : (k : ℝ) + 1 ≤ h := by exact_mod_cast hk
      linarith
    have hzS : z ∉ S := by
      intro hzS
      refine hzX (z, 0) ((hX _).2 ?_) (hself (z, 0))
      refine le_antisymm ?_ ?_
      · have := hS z 0
        rw [hB]
        exact this
      · exact Finset.card_pos.2 ⟨z, Finset.mem_inter.2 ⟨hzS, hself (z, 0)⟩⟩
    refine ⟨insert z S, by rw [Finset.card_insert_of_notMem hzS, hSk], fun w hw => ?_,
      fun y t => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hz
      · exact hSp w hw
    · have h1 := hS y t
      by_cases hzb : z ∈ ramseyBall T p y ((t : ℝ) / L)
      · have h2 : (S ∩ ramseyBall T p y ((t : ℝ) / L)).card ≠ t + 1 := fun h2 =>
          hzX (y, t) ((hX _).2 (by rw [hB]; exact h2)) (by rw [hB]; exact hzb)
        rw [Finset.insert_inter_of_mem hzb]
        have := Finset.card_insert_le z (S ∩ ramseyBall T p y ((t : ℝ) / L))
        omega
      · rw [Finset.insert_inter_of_notMem hzb]
        exact h1

theorem ramsey_alloc {N : ℕ} (T : Fin N → Fin N → Prop) (hT : ramseyIsTournament T) (n : ℕ) :
    ∀ h : Fin n → ℕ, (∀ i, 0 < h i) → ∀ f : Fin N → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) →
      13 * ((∑ i, h i : ℕ) : ℝ) ≤ ∑ z, f z →
      ∃ (p : Fin n → Fin N → ℝ) (S : Fin n → Finset (Fin N)),
        (∀ i, ramseyWeighting (p i) ∧ (S i).card = h i ∧ (∀ z ∈ S i, 0 < p i z)) ∧
        (∀ i j, i < j → Disjoint (S i) (S j)) ∧
        (∀ z, ∑ i, 12 * (h i : ℝ) * p i z ≤ f z) ∧
        (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, ramseyScore T (p i) y ≤ ramseyScore T (p i) x) ∧
        (∀ i, ramseyScattered T (p i) (12 * (h i : ℝ)) (S i)) := by
  classical
  induction n with
  | zero =>
    intro h _ f hf _
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun z => by simpa using (hf z).1, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro h hh f hf hsum
    have hh0 : (0 : ℝ) < h 0 := by exact_mod_cast hh 0
    obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 12 * (h 0 : ℝ) := ⟨_, rfl⟩
    have hL0 : 0 < L := by rw [hL]; positivity
    rw [Fin.sum_univ_succ, Nat.cast_add] at hsum
    have hrest : (0 : ℝ) ≤ ((∑ i : Fin n, h i.succ : ℕ) : ℝ) := Nat.cast_nonneg _
    obtain ⟨q, hq, hqf, hqs⟩ := ramsey_two_four N T hT f hf L hL0 (by rw [hL]; linarith)
    have hq0 : ∀ z, 0 ≤ q z := fun z => (hq.1 z).1
    obtain ⟨S₀, hSc, hSp, hSs⟩ := ramsey_three_two N T hT (h 0) (hh 0) q hq fun z => by
      rw [← hL, le_div_iff₀ hL0, mul_comm]
      exact (hqf z).trans (hf z).2
    obtain ⟨g, hg⟩ : ∃ g : Fin N → ℝ, ∀ z, g z = if z ∈ S₀ then 0 else f z - L * q z :=
      ⟨_, fun _ => rfl⟩
    have hgle : ∀ z, L * q z + g z ≤ f z := fun z => by
      rw [hg]
      have := hqf z
      split_ifs <;> linarith
    have hg0 : ∀ z, 0 ≤ g z := fun z => by
      rw [hg]
      have := hqf z
      split_ifs
      · exact le_rfl
      · linarith
    have hgsum : 13 * ((∑ i : Fin n, h i.succ : ℕ) : ℝ) ≤ ∑ z, g z := by
      have h1 : ∑ z, f z ≤ ∑ z, (g z + L * q z + if z ∈ S₀ then 1 else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hg]
        have h2 := (hf z).2
        have h3 := mul_nonneg hL0.le (hq0 z)
        split_ifs <;> linarith
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hSc, nsmul_eq_mul, hL] at h1
      linarith
    obtain ⟨p, S, h1, h2, h3, h4, h5⟩ := ih (fun i => h i.succ) (fun i => hh i.succ) g
      (fun z => ⟨hg0 z, by
        have := hgle z
        have := mul_nonneg hL0.le (hq0 z)
        linarith [(hf z).2]⟩) hgsum
    have hpos : ∀ j, ∀ y ∈ S j, 0 < g y := by
      intro j y hy
      have e1 : 0 < 12 * (h j.succ : ℝ) * p j y := by
        have := (h1 j).2.2 y hy
        have : (0 : ℝ) < h j.succ := by exact_mod_cast hh j.succ
        positivity
      refine e1.trans_le (le_trans ?_ (h3 y))
      refine Finset.single_le_sum (f := fun i : Fin n => 12 * (h i.succ : ℝ) * p i y)
        (fun i _ => ?_) (Finset.mem_univ j)
      have := ((h1 i).1.1 y).1
      positivity
    have hout : ∀ j, ∀ y ∈ S j, y ∉ S₀ := fun j y hy hy0 => by
      have := hpos j y hy
      rw [hg, ite_eq_left hy0] at this
      exact lt_irrefl _ this
    refine ⟨Fin.cons q p, Fin.cons S₀ S, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨hq, hSc, hSp⟩
      · exact h1 i
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd h (lt_irrefl _)
      · exact fun _ => Finset.disjoint_left.2 fun y hy hy' => hout j y hy' hy
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => h2 i j (Fin.succ_lt_succ_iff.1 h)
    · intro z
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hL]
      linarith [h3 z, hgle z]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => absurd h (lt_irrefl _)
      · intro _ x hx y hy
        refine hqs x y (hSp x hx) ?_
        have := hpos j y hy
        rw [hg, ite_eq_right (hout j y hy)] at this
        linarith
      · exact fun h => absurd h (Fin.not_lt_zero _)
      · exact fun h => h4 i j (Fin.succ_lt_succ_iff.1 h)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hSs
      · exact h5 i

theorem wishpool_solution : wishpool_target_prop := by
  intro N n T hT h hh hN
  obtain ⟨p, S, h1, h2, h3, h4, h5⟩ := ramsey_alloc T hT n h hh (fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast hN)
  refine ⟨p, S, h1, fun i j hij => ?_, h3, h4, h5⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact h2 i j h
  · exact (h2 j i h).symm
