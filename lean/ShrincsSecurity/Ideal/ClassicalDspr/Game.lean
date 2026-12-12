module

public import ShrincsSecurity.Ideal.ClassicalDspr.Score
public import ShrincsSecurity.Ideal.Games.Dspr
public import ShrincsSecurity.Concrete.Paths

/-!
Classical SM-DSPR for F in the ideal model (Definitions 4.10 and 4.12).
Translate both VCVio experiments using the same public seed and scoring
index. The bound holds for every target cap in Games.DsprConj.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal TweakableHash
open ShrincsSecurity ShrincsSecurity.Scheme ShrincsSecurity.Ideal
open ShrincsSecurity.Ideal.Games ShrincsSecurity.Complexity
open ShrincsSecurity.Notions.Generic HiddenSlice CollectionLemma
open SLHDSA (Adrs Bytes)

namespace ShrincsSecurity.Ideal.ClassicalDspr

open scoped Classical
variable {vp : ValidatedParams} {K Yt Dg : Type} {MB : ℕ}
  [SampleableType K]
  [Fintype Yt] [DecidableEq Yt] [SampleableType Yt] [Inhabited Yt]
  [Fintype Dg] [Inhabited Dg]
  {yb : Yt → Bytes vp.params.slParams.n}

local notation "I" => idealPr vp.params K Yt Dg MB yb
local notation "Pk" => Seed vp.params K Yt Dg MB
local notation "Fn" => (Primitives.member I ($ᵗ (Pk)) Primitives.Member.F)
local notation "E" => (embTcr (vp := vp) (fun x : Yt => [x]))
local notation "H" => ThTab vp.params Yt
local notation "C" => (chalTcr (vp := vp) (Yt := Yt) (M := Yt))

variable {p : ℕ} (B : SM_DT_DSPR_Adversary
  (Notions.smDsprMemberProblem
    ((idealPr vp.params K Yt Dg MB yb).member ($ᵗ (Seed vp.params K Yt Dg MB)) .F)
    (idealPr vp.params K Yt Dg MB yb).collection p))

/-- Both original experiments have the same first-stage handler, history and
query programs. Only the final Boolean scoring function differs. -/
noncomputable def run (pred : Bool) (pk : Pk) : ProbComp Bool := do
  let z ← (simulateQ (SM_DT_TCR_oracles (Notions.smTcrMemberProblem Fn (I).collection p) pk)
      B.choose).run ([],[])
  let o ← B.guess z.1 pk
  pure (score E pred (projTcr z.2).1 o pk.th)

omit [SampleableType Yt] [Fintype Yt] [DecidableEq Yt] [Inhabited Yt] in
theorem projected (s : List (Adrs × Yt) × List Adrs) (j : ℕ) :
    (projTcr s).1[j]? = s.1[j]?.map (fun e => (encA e.1,e.2)) := by
  simp [projTcr]

theorem predict_eq :
    SM_DT_DSPR_Experiment B = ($ᵗ (Pk) >>= run B true) := by
  unfold SM_DT_DSPR_Experiment
  refine bind_congr fun pk => ?_
  unfold run
  refine bind_congr fun z => bind_congr fun o => ?_
  obtain ⟨j,b⟩ := o
  simp only [score]
  erw [projected (Yt := Yt) z.2 j]
  cases h : z.2.1[j]? with
  | none => erw [h]; rfl
  | some e =>
    erw [h]
    obtain ⟨t,x⟩ := e
    erw [Option.map_some]
    simp only [↓reduceIte]
    apply congrArg (pure (f := ProbComp))
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl

theorem baseline_eq :
    SM_DT_DSPR_SPExperiment B = ($ᵗ (Pk) >>= run B false) := by
  unfold SM_DT_DSPR_SPExperiment
  refine bind_congr fun pk => ?_
  unfold run
  refine bind_congr fun z => bind_congr fun o => ?_
  obtain ⟨j,b⟩ := o
  simp only [score]
  erw [projected (Yt := Yt) z.2 j]
  cases h : z.2.1[j]? with
  | none => erw [h]; rfl
  | some e =>
    erw [h]
    obtain ⟨t,x⟩ := e
    erw [Option.map_some]
    simp only [Bool.false_eq_true,↓reduceIte]
    apply congrArg (pure (f := ProbComp))
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl

/-- Freeze the other components of the seed. The two scores use the same
admissible second-stage program, with the reference seed from the ideal model. -/
theorem fixed_outer {q : ℕ} (hb : Stage2ThBound I B.guess q) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂)
    (k : K) (gr : GrTab vp.params Yt Dg) (hsl : HslTab vp.params Yt MB) :
    Pr{let b ← ($ᵗ (H) >>= fun f => run B true (k,f,gr,hsl))}[b = true] ≤
    Pr{let b ← ($ᵗ (H) >>= fun f => run B false (k,f,gr,hsl))}[b = true] +
      advantageCap (Fintype.card Yt) q := by
  let P := simulateQ (stage1Th (yb := yb) (fun x : Yt => [x]) Fn gr C) B.choose
  let Q := fun st => simulateQ (stage2Th gr) (hb.progM st (seed₀ k gr hsl))
  have h₁ (pred : Bool) : ($ᵗ (H) >>= fun f => run B pred (k,f,gr,hsl)) =ᵈ
      ($ᵗ (H) >>= eager E p P Q pred) := by
    refine EvalDistEq.bind_right _ fun f => ?_
    let pk : Pk := (k,f,gr,hsl)
    unfold run
    refine (EvalDistEq.bind_congr_of_support _ fun z hz =>
      EvalDistEq.bind_left (forge_evalDistEq hb hob (hgood z.1 ?_)
        (pk := pk) (pk' := seed₀ k gr hsl) ⟨rfl, rfl⟩) _).trans (evalDistEq_of_eq ?_)
    · exact support_simulateQ_run'_subset
        (SM_DT_TCR_oracles (Notions.smTcrMemberProblem Fn (I).collection p) pk) B.choose ([], [])
        (by rw [StateT.run'_eq, support_map]; exact ⟨z, hz, rfl⟩)
    · have hs₁ := stage1_tcr (yb := yb) (fun x : Yt => [x]) Fn p (fun _ _ _ => rfl)
        pk B.choose hr
      change _ = (do
        let z ← (simulateQ (phase1E (ifaceTcr (fun x : Yt => [x]) p) pk.th) P).run ([], [])
        let o ← simulateQ (roE pk.th) (simulateQ (stage2Th pk.gr) (hb.progM z.1 (seed₀ k gr hsl)))
        pure (score E pred z.2.1 o pk.th))
      rw [← hs₁, bind_map_left]
      refine bind_congr fun z => ?_
      rw [simulateQ_roE_stage2Th k f gr hsl]
      rfl
  rw [(h₁ true).prEvent_eq, (h₁ false).prEvent_eq]
  have hlen (x : Yt) : [x].length ≤ thLen vp.params :=
    thList_length_le (vp := vp) (K := K) (Dg := Dg) (MB := MB) (yb := yb) .F x
  have hinj : Function.Injective E := by
    intro x y heq
    simpa using encL_inj (hlen x) (hlen y) heq
  exact eager_bound E p P Q hinj
    (isQueryBoundP_stage1Th (yb := yb) (fun x : Yt => [x]) Fn gr C
      (fun _ => by simp [chalTcr,isQueryBoundP_query_iff,IsROQuery]) B.choose)
    q (fun st => isQueryBoundP_stage2Th gr (hb.queryBound st _))

omit [Inhabited Yt] [Inhabited Dg] in
theorem seed_order (F : Pk → ProbComp Bool) :
    ($ᵗ (Pk) >>= F) =ᵈ
      ($ᵗ K >>= fun k => $ᵗ (GrTab vp.params Yt Dg × HslTab vp.params Yt MB) >>= fun r =>
        $ᵗ (H) >>= fun f => F (k,f,r)) := by
  have e : ($ᵗ (Pk) >>= F) =
      ($ᵗ (K × ThTab vp.params Yt × GrTab vp.params Yt Dg × HslTab vp.params Yt MB) >>=
        fun x => F x) := rfl
  rw [e, uniformSample_prod_eq]
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  rw [uniformSample_prod_eq]
  simp only [bind_assoc, pure_bind]
  exact EvalDistEq.bind_bind_swap ($ᵗ (H))
    ($ᵗ (GrTab vp.params Yt Dg × HslTab vp.params Yt MB)) (fun f r => F (k,f,r))

/-- The raw classical ideal game, for every target cap and any nonempty Yt. -/
theorem power_bound : Games.DsprConj K Yt Dg MB yb (advantageCap (Fintype.card Yt)) := by
  intro p A q hb Good hob hgood hr
  unfold SM_DT_DSPR_Advantage SM_DT_DSPR_Success SM_DT_DSPR_SPProbability
  rw [predict_eq, baseline_eq, ← prEvent_eq_evalDist_singleton,
      ← prEvent_eq_evalDist_singleton, tsub_le_iff_right, add_comm,
      (seed_order (run A true)).prEvent_eq, (seed_order (run A false)).prEvent_eq]
  exact mix _ _ _ fun k _ => mix _ _ _ fun r _ => fixed_outer A hb hob hgood hr k r.1 r.2

/-- A convenient linear corollary valid for all query budgets. -/
theorem classical : Games.DsprConj K Yt Dg MB yb (rate (Fintype.card Yt)) := by
  intro p A q hb Good hob hgood hr
  exact (power_bound (yb := yb) p A q hb Good hob hgood hr).trans
    (cap_le_rate Fintype.card_pos q)

/-- Zero positive advantage over the same-index baseline at up to a
quarter of the alphabet size. Raw prediction success can be nonzero. -/
theorem quarter {q : ℕ} (hb : Stage2ThBound I B.guess q) {Good : B.State → Prop}
    (hob : ThObliviousOn K Yt Dg MB yb Good hb.progM)
    (hgood : ∀ st ∈ support B.choose, Good st)
    (hr : B.choose.AllQueriesSatisfy ChalInRange₂)
    (hn : 64 ≤ Fintype.card Yt) (hq : 4*q ≤ Fintype.card Yt) :
    SM_DT_DSPR_Advantage B = 0 := by
  have h := power_bound (yb := yb) p B q hb Good hob hgood hr
  rw [cap_zero hn hq] at h
  exact le_antisymm h bot_le

omit [DecidableEq Yt] [Inhabited Yt] [SampleableType Yt] in
theorem rate_le (hcard : Fintype.card Yt = 2 ^ 128) (q : ℕ) :
    rate (Fintype.card Yt) q ≤ ENNReal.ofReal (Concrete.dsprRow q) := by
  unfold rate Concrete.dsprRow Concrete.smDsprBound
  rw [hcard]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  gcongr
  linarith [Nat.cast_nonneg (α := ℝ) q]

/-- The precise conjectured concrete row used by the ideal model. -/
theorem conjecture (hcard : Fintype.card Yt = 2 ^ 128) :
    Games.DsprConj K Yt Dg MB yb (fun q => ENNReal.ofReal (Concrete.dsprRow q)) := by
  intro p A q hb Good hob hgood hr
  exact (classical (yb := yb) p A q hb Good hob hgood hr).trans (rate_le hcard q)

end ShrincsSecurity.Ideal.ClassicalDspr
end
