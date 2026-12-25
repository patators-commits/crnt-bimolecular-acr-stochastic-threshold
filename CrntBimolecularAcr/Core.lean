module

public import CrntBimolecularAcr.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic

@[expose] public section

noncomputable section
open Finset Filter Set Module
open scoped BigOperators Topology

namespace CRNT
variable {S C R : ℕ}

def dil (x : State S) (i : Fin S) (t : ℝ) : State S :=
  fun j => (if j = i then t else 1) * x j

lemma vec_mem (N : CRN S C R) (r : Fin R) : vec N r ∈ W N :=
  Submodule.subset_span ⟨r, rfl⟩

lemma rate_mem (N : CRN S C R) (x : State S) :
    rateVec N x ∈ W N := by
  exact (W N).sum_mem fun r _ =>
    (W N).smul_mem _ (vec_mem N r)

lemma flux_dil (N : CRN S C R) (x : State S) (i : Fin S)
    (t : ℝ) (r : Fin R) :
    flux N (dil x i t) r =
      t ^ N.y (N.src r) i * flux N x r := by
  unfold flux dil
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  have h : (∏ j : Fin S,
      (if j = i then t else (1 : ℝ)) ^ N.y (N.src r) j) =
      t ^ N.y (N.src r) i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [h]
  ring

lemma affine (N : CRN S C R) (i : Fin S)
    (h : ∀ r, 2 ≤ N.y (N.src r) i → vec N r = 0)
    (x : State S) (t : ℝ) :
    rateVec N (dil x i t) =
      rateVec N x + (t - 1) •
        (rateVec N (dil x i 2) - rateVec N x) := by
  unfold rateVec
  rw [← Finset.sum_sub_distrib, Finset.smul_sum,
      ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [flux_dil, flux_dil]
  by_cases hr : 2 ≤ N.y (N.src r) i
  · simp [h r hr]
  · have he : N.y (N.src r) i = 0 ∨ N.y (N.src r) i = 1 :=
      by omega
    ext j
    rcases he with he | he <;>
      simp [he] <;> ring

lemma rigid (N : CRN S C R) (i : Fin S) (r : Fin R)
    (hs : 2 ≤ N.y (N.src r) i)
    (ht : 2 ≤ N.y (N.tgt r) i) : vec N r = 0 := by
  have aux (c : Fin C) (hc : 2 ≤ N.y c i) :
      ∀ j, N.y c j = if j = i then 2 else 0 := by
    intro j
    have hi : N.y c i ≤ 2 :=
      (Finset.single_le_sum (f := N.y c)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (N.bimol c)
    by_cases hj : j = i
    · subst j
      simp
      omega
    · have hh : ∑ s ∈ ({j,i} : Finset (Fin S)), N.y c s ≤ 2 :=
        (Finset.sum_le_sum_of_subset
          (Finset.subset_univ _)).trans (N.bimol c)
      rw [Finset.sum_pair hj] at hh
      rw [if_neg hj]
      omega
  ext j
  simp [vec, aux _ hs j, aux _ ht j]

lemma positive_line (x v : State S) (hx : ∀ i, 0 < x i) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (x + t • v) i := by
  rw [Filter.eventually_all]
  intro i
  have hc : Continuous (fun t : ℝ => (x + t • v) i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  exact (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hc).mem_nhds
    (by simp [hx i])

lemma no_line (N : CRN S C R) (x v : State S)
    (hv : v ≠ 0) (hw : v ∈ W N)
    (hf : Set.Finite {z | PositiveSteadyState N z ∧ StoichEquiv N x z})
    (he : ∀ᶠ t : ℝ in 𝓝 0, PositiveSteadyState N (x + t • v)) :
    False := by
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp he
  have hinj : Function.Injective (fun t : ℝ => x + t • v) := by
    intro a b hab
    have hs : a • v = b • v := add_left_cancel hab
    have hz : (a-b) • v = 0 := by
      rw [sub_smul, hs, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)
  apply ((Set.Ioo_infinite hδ).image hinj.injOn)
  apply hf.subset
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨hd ?_, ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  · unfold StoichEquiv
    rw [show x - (x + t • v) = -(t • v) by abel]
    exact (W N).neg_mem ((W N).smul_mem t hw)

theorem rank_le_one_no_finite_acr_multi (N : CRN S C R)
    (i : Fin S) (hr : finrank ℝ (W N) ≤ 1) :
    ¬ (HasACR N i ∧ IsFiniteMulti N) := by
  rintro ⟨ha, x, y, hx, hy, hxy, hc, hf⟩
  let v := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hw : v ∈ W N := by
    simpa [v] using (W N).neg_mem hc
  have hi : v i = 0 := by
    simp [v, ha.2 x y hx hy]
  have hspan : Submodule.span ℝ ({v} : Set (State S)) = W N := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hw
    · rw [finrank_span_singleton hv]
      exact hr
  have col (w : State S) (h : w ∈ W N) :
      ∃ a : ℝ, a • v = w := by
    rw [← hspan] at h
    exact Submodule.mem_span_singleton.mp h
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have detect (z : State S) (hz : rateVec N z j = 0) :
      rateVec N z = 0 := by
    obtain ⟨a, he⟩ := col _ (rate_mem N z)
    rw [← he] at hz ⊢
    simp only [Pi.smul_apply, smul_eq_mul] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hj, zero_smul]
  have low (r) (hs : 2 ≤ N.y (N.src r) i) : vec N r = 0 := by
    obtain ⟨a, he⟩ := col _ (vec_mem N r)
    have he' := congrFun he i
    simp [vec, hi] at he'
    have hnat : N.y (N.tgt r) i = N.y (N.src r) i := by
      have hh : (N.y (N.tgt r) i : ℝ) = N.y (N.src r) i :=
        by linarith
      exact_mod_cast hh
    exact rigid N i r hs (by omega)
  let z : ℝ → State S := fun t => x + t • v
  let f : ℝ → ℝ := fun t => rateVec N (z t) j
  let g : ℝ → ℝ := fun t => rateVec N (dil (z t) i 2) j - f t
  have f0 : f 0 = 0 := by simp [f, z, hx.2]
  have g0 : g 0 ≠ 0 := by
    intro hg
    have h2 : rateVec N (dil x i 2) j = 0 := by
      simpa [g, f0, z] using hg
    have hp : PositiveSteadyState N (dil x i 2) := by
      refine ⟨fun s => ?_, detect _ h2⟩
      unfold dil
      exact mul_pos (by split <;> norm_num) (hx.1 s)
    have hh := ha.2 x _ hx hp
    simp [dil] at hh
    linarith [hx.1 i]
  have cf : Continuous f := by
    simp only [f, z, rateVec, flux, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    fun_prop
  have cg : Continuous g := by
    unfold g
    apply Continuous.sub _ cf
    simp only [z, dil, rateVec, flux, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    fun_prop
  let u : ℝ → ℝ := fun t => 1 - f t / g t
  have cu : ContinuousAt u 0 :=
    continuousAt_const.sub (cf.continuousAt.div cg.continuousAt g0)
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < u t :=
    cu.eventually (Ioi_mem_nhds (show 0 < u 0 by simp [u, f0]))
  have hg : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≠ 0 :=
    (isClosed_eq cg continuous_const).isOpen_compl.eventually_mem g0
  apply no_line N x v hv hw hf
  filter_upwards [positive_line x v hx.1, hu, hg] with t hp ht hn
  have he : PositiveSteadyState N (dil (z t) i (u t)) := by
    refine ⟨fun s => ?_, detect _ ?_⟩
    · unfold dil
      exact mul_pos (by split <;> positivity) (hp s)
    · rw [affine N i low]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      change f t + (u t - 1) * g t = 0
      unfold u
      field_simp
      <;> ring
  have hu1 : u t = 1 := by
    have hh := ha.2 _ _ he hx
    simp [dil, z, hi] at hh
    exact mul_right_cancel₀ (ne_of_gt (hx.1 i))
      (by simpa using hh)
  rw [hu1] at he
  have hd : dil (z t) i 1 = z t := by ext s; simp [dil]
  rw [hd] at he
  exact he

theorem two_species_no_finite_acr_multi (N : CRN 2 C R)
    (i : Fin 2) : ¬ (HasACR N i ∧ IsFiniteMulti N) := by
  rintro ⟨ha, x, y, hx, hy, hxy, hc, hf⟩
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ x j := by
    by_contra! h
    exact hxy (funext h).symm
  have hi := ha.2 x y hx hy
  have hji : j ≠ i := by intro h; subst j; exact hj hi.symm
  let t := y j / x j
  have ht : 0 < t := div_pos (hy.1 j) (hx.1 j)
  have htx : t * x j = y j := div_mul_cancel₀ _ (ne_of_gt (hx.1 j))
  have ht1 : t ≠ 1 := by
    intro h
    rw [h, one_mul] at htx
    exact hj htx.symm
  have hd : dil x j t = y := by
    ext s
    by_cases hs : s = j
    · subst s
      simpa [dil] using htx
    · have hsi : s = i := by
        have hsj : s.val ≠ j.val := fun h => hs (Fin.ext h)
        have hji' : j.val ≠ i.val := fun h => hji (Fin.ext h)
        apply Fin.ext
        omega
      subst s
      simp [dil, Ne.symm hji, hi]
  let q (r : Fin R) :=
    (t - 1) * (t - t ^ N.y (N.src r) j) * flux N x r * vec N r j
  have hflux (r) : 0 < flux N x r :=
    mul_pos (N.pos r) (Finset.prod_pos fun s _ => pow_pos (hx.1 s) _)
  have bound (c) : N.y c j ≤ 2 :=
    (Finset.single_le_sum (f := N.y c)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (N.bimol c)
  have qform (r) (hr : N.y (N.src r) j = 2) :
      q r = (t - 1)^2 * t * flux N x r *
        (2 - (N.y (N.tgt r) j : ℝ)) := by
    simp [q, vec, hr]
    ring
  have hq (r) : 0 ≤ q r := by
    have hb := bound (N.src r)
    interval_cases he : N.y (N.src r) j
    · have hh : q r = (t-1)^2 * flux N x r *
          (N.y (N.tgt r) j : ℝ) := by
        simp only [q, vec, he, pow_zero, Nat.cast_zero, sub_zero]
        ring
      rw [hh]
      have := hflux r
      positivity
    · simp [q, he]
    · rw [qform r he]
      have hh : (N.y (N.tgt r) j : ℝ) ≤ 2 := by
        exact_mod_cast bound (N.tgt r)
      have := hflux r
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hh)
  have hsum : ∑ r, q r = 0 := by
    have h1 := congrFun hx.2 j
    have h2 := congrFun hy.2 j
    rw [← hd] at h2
    simp only [rateVec, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, flux_dil] at h1 h2
    calc
      _ = (t-1) * (t * (∑ r, flux N x r * vec N r j) -
          ∑ r, t ^ N.y (N.src r) j * flux N x r * vec N r j) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        unfold q
        ring
      _ = 0 := by rw [h1, h2]; ring
  have low (r) (hs : 2 ≤ N.y (N.src r) j) : vec N r = 0 := by
    have he := le_antisymm (bound (N.src r)) hs
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun r _ => hq r)).mp hsum r (Finset.mem_univ r)
    rw [qform r he] at hz
    have hp : 0 < (t - 1)^2 * t * flux N x r :=
      mul_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ht1)) ht)
        (hflux r)
    have hh := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hp)
    have hnat : N.y (N.tgt r) j = 2 := by
      exact_mod_cast (sub_eq_zero.mp hh).symm
    exact rigid N j r hs (by omega)
  have hzero : rateVec N (dil x j 2) = 0 := by
    have hh := hy.2
    rw [← hd, affine N j low, hx.2, sub_zero, zero_add] at hh
    exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ht1)
  have hw : y - x ∈ W N := by
    simpa using (W N).neg_mem hc
  apply no_line N x (y-x) (sub_ne_zero.mpr (Ne.symm hxy)) hw hf
  filter_upwards [positive_line x (y-x) hx.1] with a hp
  refine ⟨hp, ?_⟩
  have he : x + a • (y-x) = dil x j (1 + a * (t-1)) := by
    rw [← hd]
    ext s
    by_cases hs : s = j <;> simp [dil, hs] <;> ring
  rw [he, affine N j low, hx.2, hzero]
  simp

def witness : CRN 3 5 3 where
  y := ![![2,0,0], ![1,1,0], ![1,0,0], ![0,0,1], ![0,1,1]]
  src := ![0,2,4]
  tgt := ![1,3,0]
  k := fun _ => 1
  pos := by intro r; norm_num
  bimol := by
    intro c
    fin_cases c <;> norm_num [Fin.sum_univ_succ]

lemma witness_eq (x : State 3) (hx : PositiveSteadyState witness x) :
    x 0 = 1 ∧ x 1 * x 2 = 1 := by
  have h1 := congrFun hx.2 1
  have h2 := congrFun hx.2 2
  norm_num [rateVec, flux, vec, witness, Fin.sum_univ_succ,
    Fin.prod_univ_succ] at h1 h2
  have h : x 0 * (x 0 - 1) = 0 := by nlinarith
  have ha := sub_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left (ne_of_gt (hx.1 0)))
  exact ⟨ha, by nlinarith⟩

lemma witness_conserve (v : State 3) (hv : v ∈ W witness) :
    v 0 + v 1 + v 2 = 0 := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨r, rfl⟩ := hv
    fin_cases r <;> norm_num [vec, witness]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply]
    linarith
  | smul a x _ hx =>
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_add, ← mul_add, hx, mul_zero]

theorem c5_r3_bimolecular_witness :
    HasACR witness 0 ∧ IsFiniteMulti witness := by
  let x : State 3 := ![1,2,1/2]
  let y : State 3 := ![1,1/2,2]
  have hx : PositiveSteadyState witness x := by
    constructor
    · intro i
      fin_cases i <;> norm_num [x]
    · ext i
      fin_cases i <;>
        norm_num [rateVec, flux, vec, witness, x,
          Fin.sum_univ_succ, Fin.prod_univ_succ]
  have hy : PositiveSteadyState witness y := by
    constructor
    · intro i
      fin_cases i <;> norm_num [y]
    · ext i
      fin_cases i <;>
        norm_num [rateVec, flux, vec, witness, y,
          Fin.sum_univ_succ, Fin.prod_univ_succ]
  have hc : StoichEquiv witness x y := by
    have he : x-y =
        (3/2 : ℝ) • vec witness 0 - (3/2 : ℝ) • vec witness 1 := by
      ext i
      fin_cases i <;> norm_num [x, y, vec, witness]
    unfold StoichEquiv
    rw [he]
    exact (W witness).sub_mem
      ((W witness).smul_mem _ (vec_mem witness 0))
      ((W witness).smul_mem _ (vec_mem witness 1))
  refine ⟨⟨⟨x,hx⟩, fun a b ha hb =>
    (witness_eq a ha).1.trans (witness_eq b hb).1.symm⟩,
    x, y, hx, hy, ?_, hc, ?_⟩
  · intro he
    have := congrFun he 1
    norm_num [x,y] at this
  · apply ((Set.finite_singleton y).insert x).subset
    rintro z ⟨hz, hw⟩
    obtain ⟨ha,hp⟩ := witness_eq z hz
    have hs := witness_conserve (x-z) hw
    norm_num [x] at hs
    have hq : (z 1 - 2) * (z 1 - 1/2) = 0 := by
      nlinarith [congrArg (fun a : ℝ => a * z 1)
        (show z 1 + z 2 = 5/2 by linarith)]
    rcases mul_eq_zero.mp hq with h | h
    · left
      ext i
      fin_cases i <;> norm_num [x] <;> linarith
    · right
      change z = y
      ext i
      fin_cases i <;> norm_num [y] <;> linarith

theorem bimolecular_acr_multistationarity_sharp_threshold :
    (∀ {s c r} (N : CRN s c r) (i : Fin s),
      finrank ℝ (W N) ≤ 1 → ¬ (HasACR N i ∧ IsFiniteMulti N)) ∧
    (∀ {c r} (N : CRN 2 c r) (i : Fin 2),
      ¬ (HasACR N i ∧ IsFiniteMulti N)) ∧
    (∃ N : CRN 3 5 3, HasACR N 0 ∧ IsFiniteMulti N) :=
  ⟨fun N i => rank_le_one_no_finite_acr_multi N i,
   fun N i => two_species_no_finite_acr_multi N i,
   witness, c5_r3_bimolecular_witness⟩

end CRNT

namespace SF
open CRNT
variable {M : ℕ}

def network (k l : ℝ) (hk : 0 < k) (hl : 0 < l) : CRN 2 4 2 where
  y := ![![1,1], ![0,2], ![0,1], ![1,0]]
  src := ![0,2]
  tgt := ![1,3]
  k := ![k,l]
  pos := by intro r; fin_cases r <;> simp [hk,hl]
  bimol := by intro c; fin_cases c <;> norm_num [Fin.sum_univ_succ]

theorem deterministic (k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    HasACR (network k l hk hl) 0 ∧
    ∀ T : ℝ, l/k < T →
      ∃! x, PositiveSteadyState (network k l hk hl) x ∧
        x 0 + x 1 = T := by
  have eqn (x : State 2) (hx : PositiveSteadyState (network k l hk hl) x) :
      x 0 = l/k := by
    have h := congrFun hx.2 1
    norm_num [rateVec, flux, vec, network, Fin.sum_univ_succ,
      Fin.prod_univ_succ] at h
    apply (eq_div_iff (ne_of_gt hk)).mpr
    apply mul_right_cancel₀ (ne_of_gt (hx.1 1))
    nlinarith
  have ss (b : ℝ) (hb : 0 < b) :
      PositiveSteadyState (network k l hk hl) ![l/k,b] := by
    constructor
    · intro i
      fin_cases i <;> simp <;> positivity
    · ext i
      fin_cases i <;>
        norm_num [rateVec, flux, vec, network,
          Fin.sum_univ_succ, Fin.prod_univ_succ] <;>
        field_simp <;> ring
  refine ⟨⟨⟨_,ss 1 one_pos⟩,
    fun x y hx hy => (eqn x hx).trans (eqn y hy).symm⟩, ?_⟩
  intro T hT
  refine ⟨![l/k,T-l/k], ⟨ss _ (sub_pos.mpr hT), by simp⟩, ?_⟩
  rintro x ⟨hx,ht⟩
  have h := eqn x hx
  ext i
  fin_cases i <;> simp <;> linarith

lemma A_nonneg (i : Count M) : 0 ≤ A i := by
  unfold A
  exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)

lemma up_cast (i : Fin M) : up i.castSucc = i.succ := by
  apply Fin.ext
  change min (i.val + 1) M = i.val + 1
  exact min_eq_left i.isLt

lemma down_succ (i : Fin M) : down i.succ = i.castSucc := by
  apply Fin.ext
  simp [down]

lemma stochastic (k l e : ℝ) (hk : 0 < k) (hl : 0 < l)
    (he : 0 ≤ e) :
    (∀ f : Count M → ℝ, (∀ i, 0 ≤ f i) → ∀ i, 0 ≤ P k l e f i) ∧
    ∀ i : Count M, P k l e (fun _ => 1) i = 1 := by
  refine ⟨?_, by intro i; simp [P]⟩
  intro f hf i
  have hi : (i.val : ℝ) ≤ M := by
    exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hB : 0 ≤ birth k e i :=
    mul_nonneg (by positivity) (A_nonneg i)
  have hD : 0 ≤ death l i := by unfold death; positivity
  have hL : 0 < scale k l e M := by unfold scale; positivity
  have hbound : birth k e i + death l i ≤ scale k l e M := by
    have h1 := mul_le_mul
      (show k * i.val + e ≤ k * M + e from
        add_le_add (mul_le_mul_of_nonneg_left hi hk.le) le_rfl)
      (show A i ≤ (M : ℝ) by simp [A])
      (A_nonneg i) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hi hl.le
    unfold birth death scale
    nlinarith
  unfold P
  have haux :
      -(f i) ≤ (birth k e i * (f (up i) - f i) +
        death l i * (f (down i) - f i)) / scale k l e M := by
    apply (le_div_iff₀ hL).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hbound) (hf i),
      mul_nonneg hB (hf (up i)), mul_nonneg hD (hf (down i))]
  linarith

lemma stationarity_iff (k l e : ℝ) (hk : 0 < k) (hl : 0 < l)
    (he : 0 ≤ e) (p : Count M → ℝ) :
    Stationary k l e p ↔
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ DB k l e p := by
  have hL : 0 < scale k l e M := by unfold scale; positivity
  let J (i : Fin M) :=
    p i.castSucc * birth k e i.castSucc - p i.succ * death l i.succ
  have telescoping (f : Count M → ℝ) :
      (∑ i, p i * P k l e f i) =
      (∑ i, p i * f i) +
        (∑ i : Fin M, J i * (f i.succ - f i.castSucc)) /
          scale k l e M := by
    let B (i : Count M) := p i * birth k e i * (f (up i) - f i)
    let D (i : Count M) := p i * death l i * (f (down i) - f i)
    have hb : (∑ i, B i) = ∑ i : Fin M, B i.castSucc := by
      rw [Fin.sum_univ_castSucc]
      simp [B,birth,A]
    have hd : (∑ i, D i) = ∑ i : Fin M, D i.succ := by
      rw [Fin.sum_univ_succ]
      simp [D,death]
    calc
      _ = (∑ i, p i * f i) + ((∑ i, B i) + ∑ i, D i) /
          scale k l e M := by
        rw [← Finset.sum_add_distrib, Finset.sum_div,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold B D P
        ring
      _ = _ := by
        rw [hb,hd,← Finset.sum_add_distrib]
        apply congrArg (fun a : ℝ =>
          (∑ i, p i * f i) + a / scale k l e M)
        apply Finset.sum_congr rfl
        intro i _
        simp only [B,D,J,up_cast,down_succ]
        ring
  constructor
  · rintro ⟨hp,hn,hs⟩
    refine ⟨hp,hn,?_⟩
    intro j
    let f : Count M → ℝ := fun i => if j.val < i.val then 1 else 0
    have h := hs f
    rw [telescoping] at h
    have hz : (∑ i : Fin M, J i * (f i.succ - f i.castSucc)) = 0 := by
      apply (div_eq_zero_iff.mp
        (show (∑ i : Fin M, J i * (f i.succ - f i.castSucc)) /
          scale k l e M = 0 by linarith)).resolve_right
      exact ne_of_gt hL
    rw [Finset.sum_eq_single j] at hz
    · have hJ : J j = 0 := by simpa [f] using hz
      exact sub_eq_zero.mp hJ
    · intro i _ hij
      have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have hh : j.val < i.val + 1 ↔ j.val < i.val := by omega
      simp only [f, Fin.val_succ, Fin.val_castSucc, hh,
        sub_self, mul_zero]
    · simp
  · rintro ⟨hp,hn,hd⟩
    refine ⟨hp,hn,?_⟩
    intro f
    rw [telescoping]
    have hz (i : Fin M) : J i = 0 := sub_eq_zero.mpr (hd i)
    simp [hz]

theorem extinction (k l : ℝ) (hk : 0 < k) (hl : 0 < l)
    (p : Count M → ℝ) :
    Stationary k l 0 p ↔ p 0 = 1 ∧ ∀ i, 0 < i.val → p i = 0 := by
  rw [stationarity_iff k l 0 hk hl le_rfl]
  constructor
  · rintro ⟨_,hn,hd⟩
    have hz : ∀ i : Count M, 0 < i.val → p i = 0 := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ j ih =>
        intro _
        have hb : p j.castSucc * birth k 0 j.castSucc = 0 := by
          by_cases hj : j.val = 0
          · simp [birth,hj]
          · rw [ih (by simpa using Nat.pos_of_ne_zero hj), zero_mul]
        have hh : p j.succ * death l j.succ = 0 := (hd j).symm.trans hb
        have hdpos : 0 < death l j.succ := by
          unfold death
          rw [Fin.val_succ]
          positivity
        exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hdpos)
    rw [Fin.sum_univ_succ] at hn
    have hs (i : Fin M) : p i.succ = 0 := hz _ (by simp)
    exact ⟨by simpa [hs] using hn, hz⟩
  · rintro ⟨h0,hz⟩
    have hs (i : Fin M) : p i.succ = 0 := hz _ (by simp)
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val = 0
      · rw [show i = 0 by exact Fin.ext hi,h0]
        norm_num
      · rw [hz i (Nat.pos_of_ne_zero hi)]
    · rw [Fin.sum_univ_succ]
      simp [h0,hs]
    · intro i
      rw [hs,zero_mul]
      by_cases hi : i.val = 0
      · simp [birth,hi]
      · rw [hz _ (by simpa using Nat.pos_of_ne_zero hi),zero_mul]

theorem strict_drift (k l : ℝ) (hk : 0 < k) (hl : 0 < l) (M : ℕ) :
    tau k l M 0 = 0 ∧ (∀ i, 0 ≤ tau k l M i) ∧
    ∀ i : Count M, 0 < i.val →
      P k l 0 (tau k l M) i + 1 ≤ tau k l M i := by
  let L := scale k l 0 M
  let q : ℝ := 1 + (k * M + L) / l
  have hL : 0 < L := by unfold L scale; positivity
  have hq : 1 ≤ q := by unfold q; exact le_add_of_nonneg_right (by positivity)
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hqeq : l * (q-1) = k * M + L := by
    unfold q
    field_simp
    <;> ring
  refine ⟨by simp [tau], ?_, ?_⟩
  · intro i
    change 0 ≤ q^M - q^(M-i.val)
    exact sub_nonneg.mpr (pow_le_pow_right₀ hq (Nat.sub_le _ _))
  intro i hi
  let n : ℝ := i.val
  let u := q^(M-i.val)
  have hu : 1 ≤ u := one_le_pow₀ hq
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ i.val from hi)
  have hd : tau k l M (down i) - tau k l M i = -(q-1)*u := by
    change (q^M-q^(M-(i.val-1))) - (q^M-q^(M-i.val)) = _
    rw [show M-(i.val-1) = M-i.val+1 by omega, pow_succ]
    unfold u
    ring
  have hb : tau k l M (up i) - tau k l M i ≤ u := by
    change (q^M-q^(M-(up i).val)) - (q^M-q^(M-i.val)) ≤ _
    unfold u
    linarith [pow_nonneg hq0.le (M-(up i).val)]
  have hB : 0 ≤ birth k 0 i :=
    mul_nonneg (by positivity) (A_nonneg i)
  have hB' : birth k 0 i ≤ k * n * M := by
    unfold birth n
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left
      (show A i ≤ (M : ℝ) by simp [A]) (by positivity)
  have hmain :
      birth k 0 i * (tau k l M (up i) - tau k l M i) +
      death l i * (tau k l M (down i) - tau k l M i) ≤ -L := by
    rw [hd]
    calc
      _ ≤ k * n * M * u + l * n * (-(q-1)*u) := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_left hb hB).trans
            (mul_le_mul_of_nonneg_right hB' (by linarith))
        · exact le_rfl
      _ = -(L*n*u) := by
        linear_combination -n*u * hqeq
      _ ≤ -L := by
        have hp : 1 ≤ n*u := one_le_mul_of_one_le_of_one_le hn hu
        nlinarith [mul_le_mul_of_nonneg_left hp hL.le]
  unfold P
  have hh := (div_le_iff₀ hL).mpr
    (show birth k 0 i * (tau k l M (up i) - tau k l M i) +
      death l i * (tau k l M (down i) - tau k l M i) ≤ (-1 : ℝ)*L
      by linarith)
  unfold L at hh
  linarith

lemma weight_pos (k l e : ℝ) (hk : 0 < k) (hl : 0 < l)
    (he : 0 < e) (i : Count M) : 0 < weight k l e i := by
  unfold weight wM
  apply Finset.prod_pos
  intro j hj
  have hj' : j < M := by
    have := Finset.mem_range.mp hj
    omega
  have hp : 0 < (M : ℝ) - j :=
    sub_pos.mpr (by exact_mod_cast hj')
  positivity

lemma weight_db (k l e : ℝ) (hk : 0 < k) (hl : 0 < l)
    (i : Fin M) :
    weight k l e i.succ * death l i.succ =
      weight k l e i.castSucc * birth k e i.castSucc := by
  unfold weight wM
  rw [Fin.val_succ, Fin.val_castSucc, Finset.prod_range_succ]
  set Pr := ∏ j ∈ Finset.range i.val,
    ((j : ℝ) + e / k) * ((M : ℝ) - j) / (l / k * (j + 1))
  simp only [death, birth, A, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  have hp : (i.val : ℝ) + 1 ≠ 0 := by positivity
  field_simp

theorem recovery (k l e : ℝ) (hk : 0 < k) (hl : 0 < l)
    (he : 0 < e) (M : ℕ) :
    (∀ i, 0 < law k l e M i) ∧ DB k l e (law k l e M) ∧
    ∀ p : Count M → ℝ, Stationary k l e p ↔ p = law k l e M := by
  let Z := ∑ i : Count M, weight k l e i
  have hZ : 0 < Z :=
    Finset.sum_pos (fun i _ => weight_pos k l e hk hl he i)
      Finset.univ_nonempty
  have hp (i : Count M) : 0 < law k l e M i :=
    div_pos (weight_pos k l e hk hl he i) hZ
  have hd : DB k l e (law k l e M) := by
    intro i
    unfold law
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, weight_db k l e hk hl]
  refine ⟨hp,hd,?_⟩
  intro p
  rw [stationarity_iff k l e hk hl he.le]
  constructor
  · rintro ⟨_,hn,hdb⟩
    have hprop (i : Count M) : p i = p 0 * weight k l e i := by
      induction i using Fin.induction with
      | zero => simp [weight,wM]
      | succ i ih =>
        have hdpos : 0 < death l i.succ := by
          unfold death
          rw [Fin.val_succ]
          positivity
        apply mul_right_cancel₀ (ne_of_gt hdpos)
        rw [← hdb i, ih, mul_assoc, mul_assoc, weight_db k l e hk hl]
    have h0 : p 0 * Z = 1 := by
      unfold Z
      rw [Finset.mul_sum]
      simpa only [← hprop] using hn
    ext i
    rw [hprop]
    change p 0 * weight k l e i = weight k l e i / Z
    apply (eq_div_iff (ne_of_gt hZ)).mpr
    calc
      _ = p 0 * Z * weight k l e i := by ring
      _ = _ := by rw [h0,one_mul]
  · rintro rfl
    refine ⟨fun i => (hp i).le, ?_, hd⟩
    unfold law
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)

lemma moment_bound (k l e : ℝ) (hk : 0 < k) (hl : 0 < l)
    (he : 0 < e) (p : Count M → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hd : DB k l e p) :
    mean p ≤ cap k l e ∧ second p ≤ cap k l e * (mean p + 1) := by
  let L := cap k l e
  have hL : 0 < L := by unfold L cap; positivity
  have edge (i : Fin M) : p i.castSucc * A i.castSucc ≤ L * p i.succ := by
    have hden : 0 < k * (i.val : ℝ) + e := by positivity
    have hcoef : l * ((i.val : ℝ)+1) ≤ L * (k * i.val + e) := by
      have h₁ : l / k * k = l := div_mul_cancel₀ _ (ne_of_gt hk)
      have h₂ : l / e * e = l := div_mul_cancel₀ _ (ne_of_gt he)
      have h₃ : 0 ≤ l / k * e := by positivity
      have h₄ : 0 ≤ l / e * (k * (i.val : ℝ)) := by positivity
      unfold L cap
      calc
        _ = l / k * k * i.val + l / e * e := by
          rw [h₁, h₂]
          ring
        _ ≤ _ := by nlinarith only [h₃, h₄]
    apply le_of_mul_le_mul_right _ hden
    have hh := hd i
    simp only [birth,death,Fin.val_castSucc,Fin.val_succ,
      Nat.cast_add,Nat.cast_one] at hh
    calc
      _ = p i.succ * (l * (i.val + 1 : ℝ)) := by
        rw [← hh]
        ring
      _ ≤ p i.succ * (L * (k * i.val + e)) :=
        mul_le_mul_of_nonneg_left hcoef (hp _)
      _ = _ := by ring
  constructor
  · unfold mean
    rw [Fin.sum_univ_castSucc]
    have htop : A (Fin.last M) = 0 := by simp [A]
    rw [htop,mul_zero,add_zero]
    calc
      _ ≤ ∑ i : Fin M, L * p i.succ :=
        Finset.sum_le_sum fun i _ => edge i
      _ ≤ ∑ i : Count M, L * p i := by
        rw [Fin.sum_univ_succ]
        exact le_add_of_nonneg_left (mul_nonneg hL.le (hp _))
      _ = _ := by rw [← Finset.mul_sum,hn,mul_one]
  · unfold second
    rw [Fin.sum_univ_castSucc]
    have htop : A (Fin.last M) = 0 := by simp [A]
    rw [htop]
    norm_num
    calc
      _ ≤ ∑ i : Fin M, L * (p i.succ * A i.succ + p i.succ) := by
        apply Finset.sum_le_sum
        intro i _
        have ha : A i.castSucc = A i.succ + 1 := by
          simp [A]
          <;> ring
        calc
          _ = p i.castSucc * A i.castSucc * A i.castSucc := by ring
          _ ≤ L * p i.succ * A i.castSucc :=
            mul_le_mul_of_nonneg_right (edge i) (A_nonneg _)
          _ = _ := by rw [ha]; ring
      _ ≤ ∑ i : Count M, L * (p i * A i + p i) := by
        rw [Fin.sum_univ_succ]
        exact le_add_of_nonneg_left
          (mul_nonneg hL.le (add_nonneg
            (mul_nonneg (hp _) (A_nonneg _)) (hp _)))
      _ = _ := by
        rw [← Finset.mul_sum,Finset.sum_add_distrib,hn]
        rfl

lemma moment_identity (k l e : ℝ) (hk : 0 < k)
    (p : Count M → ℝ) (hn : ∑ i, p i = 1) (hd : DB k l e p) :
    (M : ℝ) * (mean p - l/k) =
      second p - (e+l)/k * mean p := by
  have balance : ∑ i, p i * birth k e i = ∑ i, p i * death l i := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ
      (fun i : Count M => p i * death l i)]
    simp only [birth, A, Fin.val_last, sub_self, mul_zero, add_zero,
      death, Fin.val_zero, Nat.cast_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => hd i
  have hpoly :
      k * (M : ℝ) * mean p - k * second p + (e+l) * mean p -
        l * M * (∑ i, p i) = 0 := by
    unfold mean second
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [← sub_eq_zero] at balance
    rw [← Finset.sum_sub_distrib] at balance
    refine Eq.trans ?_ balance
    apply Finset.sum_congr rfl
    intro i _
    unfold birth death A
    ring
  rw [hn] at hpoly
  field_simp
  <;> linarith

theorem concentration (k l e : ℝ) (hk : 0 < k) (hl : 0 < l)
    (he : 0 < e) (hM : 0 < M) :
    |mean (law k l e M) - l/k| ≤
      cap k l e * (cap k l e + 1 + (e+l)/k) / M := by
  let p := law k l e M
  let L := cap k l e
  obtain ⟨hpos,hd,hu⟩ := recovery k l e hk hl he M
  have hs : Stationary k l e p := (hu p).mpr rfl
  obtain ⟨hp,hn,_⟩ := hs
  obtain ⟨h1,h2⟩ := moment_bound k l e hk hl he p hp hn hd
  have hi := moment_identity k l e hk p hn hd
  have hE : 0 ≤ mean p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (A_nonneg i)
  have hS : 0 ≤ second p :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
  have hL : 0 < cap k l e := by unfold cap; positivity
  have hC : 0 < (e+l)/k := by positivity
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  apply (le_div_iff₀ hm).mpr
  rw [mul_comm, ← abs_of_pos hm, ← abs_mul]
  change |(M : ℝ) * (mean p - l/k)| ≤ _
  rw [hi]
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hC.le,
      mul_nonneg hL.le (show 0 ≤ cap k l e + 1 by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hL.le,
      mul_nonneg hC.le hE, mul_nonneg hC.le hL.le]

theorem stochastic_acr_extinction_and_basal_floor_recovery
    (k l e : ℝ) (hk : 0 < k) (hl : 0 < l) (he : 0 < e)
    (M : ℕ) (hM : 0 < M) :
    (∃ N : CRNT.CRN 2 4 2,
      N.y = sfY ∧ N.src = sfSrc ∧ N.tgt = sfTgt ∧ N.k = ![k, l] ∧
      CRNT.HasACR N 0 ∧
      ∀ T : ℝ, l/k < T → ∃! x,
        CRNT.PositiveSteadyState N x ∧ x 0 + x 1 = T) ∧
    (∀ p : Count M → ℝ, Stationary k l 0 p ↔
      p 0 = 1 ∧ ∀ i, 0 < i.val → p i = 0) ∧
    (tau k l M 0 = 0 ∧ (∀ i, 0 ≤ tau k l M i) ∧
      ∀ i : Count M, 0 < i.val →
        P k l 0 (tau k l M) i + 1 ≤ tau k l M i) ∧
    (∀ i, 0 < law k l e M i) ∧ DB k l e (law k l e M) ∧
    (∀ p : Count M → ℝ, Stationary k l e p ↔ p = law k l e M) ∧
    |mean (law k l e M) - l/k| ≤
      cap k l e * (cap k l e + 1 + (e+l)/k) / M := by
  obtain ⟨hp, hd, hu⟩ := recovery k l e hk hl he M
  obtain ⟨hacr, huniq⟩ := deterministic k l hk hl
  exact ⟨⟨network k l hk hl, rfl, rfl, rfl, rfl, hacr, huniq⟩,
    extinction k l hk hl, strict_drift k l hk hl M,
    hp, hd, hu, concentration k l e hk hl he hM⟩

end SF

end
