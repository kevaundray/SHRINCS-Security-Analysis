module

public import ShrincsSecurity.Ideal.Extend.TheoremAll

/-!
Account for keyed queries using the lengths of the two logs at the
stage transition. A second-stage program can use the remaining allowance
for its particular first-stage result.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open OracleComp OracleSpec ENNReal TweakableHash
open scoped Classical

namespace ShrincsSecurity.Ideal.Pathwise
open Scheme Shrincs Complexity
open SLHDSA (Adrs Byte Bytes)

variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [Fintype K] [DecidableEq K] [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [DecidableEq Dg] [SampleableType Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}
  {Msg : Type} [DecidableEq Msg] (enc : MsgEnc Msg)

local notation "I" => idealPr vp.params K Yt Dg MB yb

/-- The decidable equality of the `H_msg^sf` inputs used by the runtime of Definition 4.15. -/
noncomputable local instance (priority := high) pathDecEq :
    DecidableEq (Fxmss.Rom.RoIn I (BMsg I Msg)) :=
  Shrincs.instDecidableEqRoIn I Msg

variable {qs qsl qh L ξ : ℕ}

/-- Use the two actual first-stage log lengths.
Second-stage allowances may depend on the first-stage result and tables. -/
def Residual (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) (b : ℕ) : Prop :=
  ∀ z ∈ support (A.stage1 K Yt Dg MB yb Msg), ∃ u v : ℕ,
    z.2.2.logP.length + u ≤ b ∧ z.2.2.logM.length + v ≤ b ∧
    (∀ pk, (A.forge z.1.2 z.1.1 pk).IsQueryBoundP (IsA2Prf K Yt Dg MB yb Msg) u) ∧
    (∀ pk, (A.forge z.1.2 z.1.1 pk).IsQueryBoundP (IsA2PrfMsg K Yt Dg MB yb Msg) v)

/- The next two proofs adapt All/Compare.lean. The only changed
estimate is the one for the two combined log lengths. -/
theorem err_le {b : ℕ} (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ)
    (hb : Residual A b)
    {z : (Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg}
    (hz : z ∈ support (A.stage1 K Yt Dg MB yb Msg)) :
    Pr{let w ← errA enc A z}[QA w] ≤
      (A.q₁ : ℝ≥0∞) / Fintype.card K +
        ((b : ℝ≥0∞) / Fintype.card K + (b : ℝ≥0∞) / Fintype.card K) := by
  have hq := (A.stage1_inv hz).1
  obtain ⟨u, v, hu, hv, hPu, hMv⟩ := hb z hz
  have hlog : ∀ key, ∀ r ∈ support (runB enc A z key),
      r.2.1.2.logP.length ≤ b ∧ r.2.1.2.logM.length ≤ b := by
    intro key r hr
    have h := bigA_logs_le enc key.2.1 key.1.1 key.1.1.k _ (hPu _) (hMv _) _ r hr
    exact ⟨h.1.trans hu, h.2.trans hv⟩
  change Pr{let w ← errA enc A z}[w.1 ∈ w.2.1 ∨
    (w.2.2.1 ∈ w.2.2.2.2.logP ∨ w.2.2.2.1 ∈ w.2.2.2.2.logM)] ≤ _
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ ((prEvent_or_le _ _ _).trans
    (add_le_add ?_ ?_)))
  · unfold errA
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun skSeed _ => ?_
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun skPrf _ => ?_
    refine (prEvent_bind_mono_of_forall_le_of_support _ _ (fun k => (pure k : ProbComp K)) _
      (fun k => k ∈ z.2.1.log) fun k _ => ?_).trans ?_
    · by_cases hk : k ∈ z.2.1.log
      · exact (prEvent_le_one _).trans (by simp [hk])
      · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun w hw hw' => ?_)
          zero_le
        simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
        obtain ⟨_, _, _, _, rfl⟩ := hw
        exact hk hw'
    · rw [bind_pure]
      exact prob_mem_list_le _ hq
  · unfold errA
    refine prob_index_le _
      (fun s' : K × PrfTab K Yt => do
        let skPrf ← $ᵗ (K × PrfMsgTab K Yt MB)
        let k ← $ᵗ K
        let s ← $ᵗ (Slice vp.params Yt Dg MB)
        let r ← runB enc A z (keyOf z.1.1 s' skPrf (mkSeed k s))
        pure (k, skPrf.1, r.2.1.2))
      (fun i x => (x.1, z.2.1.log, i, x.2.1, x.2.2)) (fun i s' => ?_) _ (fun s' x hx => ?_)
    · obtain ⟨i', t⟩ := s'
      simp only [map_bind, map_pure]
      refine bind_congr fun skPrf => bind_congr fun k => bind_congr fun s => ?_
      obtain ⟨j, u⟩ := skPrf
      rw [runB_index enc A z z.1.1 i i' j j t u (mkSeed k s)]
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨_, _, _, _, _, _, r, hr, rfl⟩ := hx
      exact prob_mem_list_le _ (hlog _ r hr).1
  · unfold errA
    refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun skSeed _ => ?_
    refine prob_index_le _
      (fun s' : K × PrfMsgTab K Yt MB => do
        let k ← $ᵗ K
        let s ← $ᵗ (Slice vp.params Yt Dg MB)
        let r ← runB enc A z (keyOf z.1.1 skSeed s' (mkSeed k s))
        pure (k, r.2.1.2))
      (fun j x => (x.1, z.2.1.log, skSeed.1, j, x.2)) (fun j s' => ?_) _ (fun s' x hx => ?_)
    · obtain ⟨j', u⟩ := s'
      obtain ⟨i, t⟩ := skSeed
      simp only [map_bind, map_pure]
      refine bind_congr fun k => bind_congr fun s => ?_
      rw [runB_index enc A z z.1.1 i i j j' t u (mkSeed k s)]
    · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hx
      obtain ⟨_, _, _, _, r, hr, rfl⟩ := hx
      exact prob_mem_list_le _ (hlog _ r hr).2

/-- **The faithful game against the lifted session-seed game.** -/
theorem compare {b : ℕ} [Fintype Msg] [Nontrivial Msg]
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl qh L ξ) (hb : Residual A b) :
    trueSuccA enc A ≤
      Shrincs.succ I Msg enc (lift enc (A.toIdeal K Yt Dg MB yb Msg)).toShrincsAdversary +
        ((A.q₁ : ℝ≥0∞) / Fintype.card K +
          ((b : ℝ≥0∞) / Fintype.card K + (b : ℝ≥0∞) / Fintype.card K)) := by
  rw [trueSuccA, Shrincs.succ, Notions.ShrincsScheme.succ, runtime_evalDist_true,
    experiment_lift_eq]
  simp only [simulateQ_bind, StateT.run_bind, OracleComp.liftComp_eq_liftM,
    OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left]
  have hc : ∀ {β : Type}
      (G : Structure × (A.toIdeal K Yt Dg MB yb Msg).State → ProbComp β),
      (A.toIdeal K Yt Dg MB yb Msg).chooseShape >>= G =
        A.stage1 K Yt Dg MB yb Msg >>= fun z => G (z.1.1, (z.1.2, z.2)) := fun G => by
    exact bind_map_left (fun z : (Structure × A.State) × ASt (vp := vp) K Yt Dg MB Msg =>
      (z.1.1, (z.1.2, z.2))) _ G
  rw [hc]
  unfold gameA
  refine (prEvent_bind_le_add_supp (A.stage1 K Yt Dg MB yb Msg) (e := errA enc A)
    _ _ QA fun z hz => ?_).trans
    (add_le_add le_rfl (prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz =>
      err_le enc A hb hz))
  dsimp only
  by_cases hv : (scheme I Msg enc).ValidShape z.1.1
  swap
  · simp [hv]
  simp only [hv, not_true_eq_false, ↓reduceIte, keygen_eq_keyOf, simulateQ_bind,
    StateT.run_bind, OracleSpec.simulateQ_romImpl_liftM_run, bind_map_left, pure_bind,
    uniformSample_mkSeed, bind_assoc]
  obtain ⟨-, hfresh, -, -, hkf⟩ := A.stage1_inv hz
  unfold errA
  refine prEvent_bind_le_add_supp _ _ _ QA fun skSeed _ => ?_
  refine prEvent_bind_le_add_supp _ _ _ QA fun skPrf _ => ?_
  refine prEvent_bind_le_add_supp _ _ _ QA fun k _ => ?_
  by_cases hk : k ∈ z.2.1.log
  · refine (prEvent_le_one _).trans (le_add_left (le_of_eq (Eq.symm ?_)))
    refine (prEvent_eq_one_iff _ _).2 fun w hw => ?_
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨_, _, _, _, rfl⟩ := hw
    exact .inl hk
  obtain ⟨hC, hT⟩ := hfresh k hk
  have hS : sliceAt z.2.1.C k = $ᵗ (Slice vp.params Yt Dg MB) := by simp [sliceAt, hC]
  have hP : ∀ s : Slice vp.params Yt Dg MB, progC (yb := yb) z.2.1.T (mkSeed k s) = ∅ :=
    fun s => by
      ext y
      simp [progC, mkSeed, hT]
  simp only [hS, hP]
  refine prEvent_bind_le_add_supp _ _ _ QA fun s _ => ?_
  obtain ⟨iP, tP⟩ := skSeed
  obtain ⟨iM, tM⟩ := skPrf
  by_cases hb : BadK iP iM z.2.2
  · refine (prEvent_le_one _).trans (le_add_left (le_of_eq (Eq.symm ?_)))
    refine (prEvent_eq_one_iff _ _).2 fun w hw => ?_
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
    obtain ⟨r, hr, rfl⟩ := hw
    refine .inr (simulateQ_run_preservesInv _ (BadA (yb := yb) iP iM)
      (preservesInv_bigA enc _ _ k iP iM _ fun t s z hz => kAns_ext t s hz) _ _ ?_ r hr)
    exact hb
  have hpP : patchP z.2.2 iP tP = tP := funext fun x => by
    have : z.2.2.cacheP (iP, x) = none := by
      by_contra hne
      exact hb (.inl (hkf.1 iP x hne))
    simp [patchP, this]
  have hpM : patchM z.2.2 iM tM = tM := funext fun x => by
    have : z.2.2.cacheM (iM, x) = none := by
      by_contra hne
      exact hb (.inr (hkf.2 iM x hne))
    simp [patchM, this]
  simp only [hpP, hpM]
  rw [show (A.toIdeal K Yt Dg MB yb Msg).forge (z.1.2, z.2) z.1.1 = fun pkv =>
    (simulateQ (a2Impl K Yt Dg MB yb Msg pkv.1 (kAns K Yt Dg MB)) (A.forge z.1.2 z.1.1 pkv)).run'
      z.2 from rfl]
  rw [prEvent_bind_pure_eq]
  rw [run_tailA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s))
      (fun k' => a2Impl K Yt Dg MB yb Msg k' (kAnsH K Yt Dg MB iP iM tP tM))
      (A.forge z.1.2 z.1.1) z.2 ∅,
    run_tailA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s))
      (fun k' => a2Impl K Yt Dg MB yb Msg k' (kAns K Yt Dg MB)) (A.forge z.1.2 z.1.1) z.2 ∅]
  refine (UntilBad.prEvent_bind_le_add_bad
    (agreeUntilBad_bigA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).2.1 (mkSeed k s) k iP
      iM tP tM)
    (preservesInv_bigA enc _ _ k iP iM _ fun t s z hz => kAnsH_ext iP iM tP tM t s hz)
    (preservesInv_bigA enc _ _ k iP iM _ fun t s z hz => kAns_ext t s hz) _ _ _ _).trans
    (add_le_add le_rfl ?_)
  rw [show runB enc A z (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)) =
    (simulateQ (bigA enc (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).2.1 (mkSeed k s)
      (a2Impl K Yt Dg MB yb Msg k (kAns K Yt Dg MB)))
      (A.forge z.1.2 z.1.1 (k, (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).1.2.1,
        (keyOf z.1.1 (iP, tP) (iM, tM) (mkSeed k s)).1.2.2))).run (z.2, ((0, []), ∅)) from rfl,
    prEvent_bind_pure_eq]
  exact prEvent_mono_of_support _ _ _ fun r _ hr => .inr hr

/-- A bookkeeping record with room for b reads in each stage separately.
The paper's b is used when applying the numerical comparison. -/
def Caps {b : ℕ} (A : IdealForgerA K Yt Dg MB yb Msg qs qsl (b+b) L (b+b)) : Prop :=
  A.th₁ = b ∧ A.hsl₁ = b ∧ A.sro₁ = b

/- The forwarding proof from All/Forger.lean needs only the second-stage caps. -/
noncomputable def reduced {b : ℕ}
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl (b+b) L (b+b))
    (hc : Caps A) :
    IdealForger K Yt Dg MB yb Msg qs b L b where
  State := A.State × ASt (vp := vp) K Yt Dg MB Msg
  chooseShape := (fun z => (z.1.1, (z.1.2, z.2))) <$> A.stage1 K Yt Dg MB yb Msg
  forge st S pk := A.forgeR K Yt Dg MB yb Msg st.1 S st.2 pk
  signBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact IsQueryBoundP.simulateQ_run_StateT_of_step (A.signBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ _ => trivial) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ h => h.elim)) _
  sroBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.sroBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ h => h.elim) (fun _ _ => trivial)) _).mono (by rw [hc.2.2]; omega)
  thBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.thBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ _ => trivial)
        (fun _ h => h.elim) (fun _ h => h.elim)) _).mono (by rw [hc.1]; omega)
  hslBound st S pk := by
    rw [IdealForgerA.forgeR, StateT.run'_eq, isQueryBoundP_map_iff]
    exact (IsQueryBoundP.simulateQ_run_StateT_of_step (A.hslBound _ _ _)
      (a2Impl_step pk.1 _ _ _ (fun _ h => h) (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ _ => trivial) (fun _ h => h.elim)) _).mono (by rw [hc.2.1]; omega)
  anchors_le z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact A.anchors_le _ (A.mem_support_stage1 hw)
  tag_lt z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact A.tag_lt _ (A.mem_support_stage1 hw)

variable [Fintype Msg] [Nontrivial Msg]

/-- Apply the existing lifted theorem at the original budget, with the same hypothesis
on the SM-DSPR term. Arithmetic as in Ideal/Extend/TheoremAll.lean. -/
theorem residual_le_boundG (hinj : Function.Injective yb)
    (hn : vp.params.n = 128) (hw : vp.params.w = 16) (hV1 : Complexity.Vsf vp.params = 497)
    (hV2 : Slhdsa.Vsl vp.params = 2741) (hp : 0 < Grinding.pSum vp.params)
    (heps : Grinding.epsGc vp.params < 1 / 2 ^ 994)
    (hWsf : SfWordsFit vp.params) (hWsl : SlWordsFit vp.params.slParams)
    (hlsf : vp.params.lsf ≤ 2 ^ 32)
    (hab : SLHDSA.Security.ApprovedAddressBounds vp.params.slParams) (hlsf2 : vp.params.lsf ≠ 2)
    (hK : Fintype.card K = 2 ^ 128) (hcard : Fintype.card Yt = 2 ^ 128)
    (hdig : Fintype.card Dg = 2 ^ 256) (henc : enc.Injective) (hfit : MsgFits K Yt Dg MB yb Msg enc)
    {dspr : ℕ → ℝ≥0∞} (hconj : Games.DsprConj K Yt Dg MB yb dspr)
    (hdspr : ∀ q : ℕ, dspr q ≤ ENNReal.ofReal (Concrete.dsprRow q))
    (hh : vp.sl.params.h = 45) (hk : vp.sl.params.k = 10) (ha : vp.sl.params.a = 13)
    {qs qsl L ξ : ℕ} (hqsl : qsl ≤ 2 ^ 40)
    (A : IdealForgerA K Yt Dg MB yb Msg qs qsl (ξ+ξ) L (ξ+ξ)) (hc : Caps A) (hr : Residual A ξ) :
    trueSuccA enc A ≤ ENNReal.ofReal (Extend.boundG ξ) := by
  have hcard' : Fintype.card Yt = 2 ^ vp.params.n := by rw [hn, hcard]
  have hdig' : Fintype.card Dg ≤ 2 ^ (2 * vp.params.n) := by rw [hn, hdig]
  have hs : ∀ st S pk, ((reduced A hc).forge st S pk).IsQueryBoundP
      (IsSlSignQ K Yt Dg MB yb Msg) (2^40) :=
    fun st S pk => (A.toIdeal_slSignBound st S pk).mono hqsl
  have hlo := succ_lift_le_idealBound_slcap enc hinj hcard' hdig' hp henc hfit hWsf hWsl
    hlsf hab hlsf2 hconj (reduced A hc) hs
  refine (compare enc A hr).trans ((add_le_add hlo le_rfl).trans ?_)
  have hitsr : ENNReal.ofReal (Concrete.itsrBound vp.sl.params.h vp.sl.params.k
      (2 ^ vp.sl.params.a) (2 ^ 40) (2 ^ 128) ξ) ≤
      ENNReal.ofReal (Concrete.itsrSl (ξ + 1)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hh, hk, ha]
    exact Concrete.itsrSl_mono (Nat.le_succ ξ)
  rw [hK, hcard, hdig, hV1, hV2, hw]
  have hd : dspr (ξ + 2741) ≤ ENNReal.ofReal (Concrete.dsprRow ((ξ : ℝ) + 2741)) := by
    have := hdspr (ξ + 2741)
    rwa [Nat.cast_add, Nat.cast_ofNat] at this
  have e1 : ((2 ^ 128 : ℕ) : ℝ≥0∞) = 2 ^ 128 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  have e2 : ((2 ^ 256 : ℕ) : ℝ≥0∞) = 2 ^ 256 := by rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [e1, e2]
  have hq₁ : A.q₁ ≤ 3 * ξ := by
    unfold IdealForgerA.q₁
    rw [hc.1, hc.2.1, hc.2.2]
    omega
  rw [show ∀ a u v : ℝ≥0∞, a + (u + (v + v)) = a + v + v + u from by intros; ring]
  exact Extend.idealBound_add_le_boundG (le_refl ξ) hq₁ hitsr hd (ENNReal.ofReal_le_ofReal heps.le)

end ShrincsSecurity.Ideal.Pathwise
end
