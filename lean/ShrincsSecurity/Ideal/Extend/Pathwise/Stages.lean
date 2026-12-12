module

public import ShrincsSecurity.Ideal.Extend.Pathwise.Bridge
public import ShrincsSecurity.Ideal.Extend.Pathwise.Meter

/-!
Stop each stage before any query would exceed its allowance. Carry
the counters through the transition and preserve the shape conditions.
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

variable {qs qsl qh L ξ : ℕ}

variable (K Yt Dg MB yb Msg) in
/-- No query-count hypotheses. The original shape side conditions remain. -/
structure Plan (L : ℕ) where
  /-- State passed from the structure phase to the signing phase. -/
  State : Type
  /-- The structure phase. -/
  chooseShape : OracleComp (A1Spec K Yt Dg MB yb Msg) (Structure × State)
  /-- The signing phase on `(k, PK.sl, PK.sf)`. -/
  forge : State → Structure → K × Yt × Yt →
    OracleComp (A2Spec K Yt Dg MB yb Msg) (Msg × Shrincs.Sig I)
  anchors_le : ∀ z ∈ support chooseShape, z.1.TreeValid vp.params.hsf → z.1.anchors.card ≤ L
  tag_lt : ∀ z ∈ support chooseShape, z.1.tag < 2 ^ 32

inductive Kind where
  | th | hsl | sro | prf | prfMsg | sign | slSign
  deriving DecidableEq
abbrev Counts := Kind → ℕ

def limits (qs qsl b : ℕ) : Counts
  | .sign => qs
  | .slSign => qsl
  | _ => b

variable (K Yt Dg MB yb Msg) in
def cost1 : Kind → (A1Spec K Yt Dg MB yb Msg).Domain → Prop
  | .th => IsA1Th K Yt Dg MB yb Msg
  | .hsl => IsA1Hsl K Yt Dg MB yb Msg
  | .sro => IsA1Sro K Yt Dg MB yb Msg
  | .prf => IsA1Prf K Yt Dg MB yb Msg
  | .prfMsg => IsA1PrfMsg K Yt Dg MB yb Msg
  | .sign => fun _ => False
  | .slSign => fun _ => False

instance (j : Kind) : DecidablePred (cost1 K Yt Dg MB yb Msg j) := by
  cases j <;> unfold cost1 <;> infer_instance

variable (K Yt Dg MB yb Msg) in
def cost2 : Kind → (A2Spec K Yt Dg MB yb Msg).Domain → Prop
  | .th => IsA2Th K Yt Dg MB yb Msg
  | .hsl => IsA2Hsl K Yt Dg MB yb Msg
  | .sro => IsA2Sro K Yt Dg MB yb Msg
  | .prf => IsA2Prf K Yt Dg MB yb Msg
  | .prfMsg => IsA2PrfMsg K Yt Dg MB yb Msg
  | .sign => IsA2Sign K Yt Dg MB yb Msg
  | .slSign => IsA2SlSign K Yt Dg MB yb Msg

instance (j : Kind) : DecidablePred (cost2 K Yt Dg MB yb Msg j) := by
  cases j <;> unfold cost2 <;> infer_instance

local notation "C₁" => cost1 K Yt Dg MB yb Msg
local notation "C₂" => cost2 K Yt Dg MB yb Msg

/-- The extra state carries the seven accumulated counts across the transition. -/
def pack {S : Type} (z : (Structure × S) × Counts) : Structure × S × Counts :=
  (z.1.1,z.1.2,z.2)

/-- Two syntactic caps of b on each family are enough to represent the
stopped procedure in the existing IdealForgerA structure. The stronger joint bound
is established separately and used in the numerical theorem. -/
noncomputable def stopped (P : Plan K Yt Dg MB yb Msg L) (qs qsl b : ℕ) :
    IdealForgerA K Yt Dg MB yb Msg qs qsl (b+b) L (b+b) where
  State := P.State × Counts
  chooseShape := pack <$> cut C₁ (limits qs qsl b) P.chooseShape 0
  forge z S pk := Prod.fst <$> cut C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2
  th₁ := b
  hsl₁ := b
  sro₁ := b
  prf₁ := b
  prfMsg₁ := b
  th₁Bound := by
    rw [isQueryBoundP_map_iff]
    exact cut_bound C₁ (limits qs qsl b) P.chooseShape 0 .th _ (fun _ => Iff.rfl)
  th₁_le := Nat.le_add_right _ _
  hsl₁Bound := by
    rw [isQueryBoundP_map_iff]
    exact cut_bound C₁ (limits qs qsl b) P.chooseShape 0 .hsl _ (fun _ => Iff.rfl)
  hsl₁_le := Nat.le_add_right _ _
  sro₁Bound := by
    rw [isQueryBoundP_map_iff]
    exact cut_bound C₁ (limits qs qsl b) P.chooseShape 0 .sro _ (fun _ => Iff.rfl)
  sro₁_le := Nat.le_add_right _ _
  prf₁Bound := by
    rw [isQueryBoundP_map_iff]
    exact cut_bound C₁ (limits qs qsl b) P.chooseShape 0 .prf _ (fun _ => Iff.rfl)
  prf₁_le := Nat.le_add_right _ _
  prfMsg₁Bound := by
    rw [isQueryBoundP_map_iff]
    exact cut_bound C₁ (limits qs qsl b) P.chooseShape 0 .prfMsg _ (fun _ => Iff.rfl)
  prfMsg₁_le := Nat.le_add_right _ _
  thBound z S pk := by
    rw [isQueryBoundP_map_iff, Nat.add_sub_cancel]
    exact (cut_bound C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2 .th
      (IsA2Th K Yt Dg MB yb Msg) (fun _ => Iff.rfl)).mono (Nat.sub_le _ _)
  hslBound z S pk := by
    rw [isQueryBoundP_map_iff, Nat.add_sub_cancel]
    exact (cut_bound C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2 .hsl
      (IsA2Hsl K Yt Dg MB yb Msg) (fun _ => Iff.rfl)).mono (Nat.sub_le _ _)
  sroBound z S pk := by
    rw [isQueryBoundP_map_iff, Nat.add_sub_cancel]
    exact (cut_bound C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2 .sro
      (IsA2Sro K Yt Dg MB yb Msg) (fun _ => Iff.rfl)).mono (Nat.sub_le _ _)
  prfBound z S pk := by
    rw [isQueryBoundP_map_iff, Nat.add_sub_cancel]
    exact (cut_bound C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2 .prf
      (IsA2Prf K Yt Dg MB yb Msg) (fun _ => Iff.rfl)).mono (Nat.sub_le _ _)
  prfMsgBound z S pk := by
    rw [isQueryBoundP_map_iff, Nat.add_sub_cancel]
    exact (cut_bound C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2 .prfMsg
      (IsA2PrfMsg K Yt Dg MB yb Msg) (fun _ => Iff.rfl)).mono (Nat.sub_le _ _)
  signBound z S pk := by
    rw [isQueryBoundP_map_iff]
    exact (cut_bound C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2 .sign
      (IsA2Sign K Yt Dg MB yb Msg) (fun _ => Iff.rfl)).mono (Nat.sub_le _ _)
  slSignBound z S pk := by
    rw [isQueryBoundP_map_iff]
    exact (cut_bound C₂ (limits qs qsl b) (P.forge z.1 S pk) z.2 .slSign
      (IsA2SlSign K Yt Dg MB yb Msg) (fun _ => Iff.rfl)).mono (Nat.sub_le _ _)
  anchors_le z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact P.anchors_le _ (cut_safe C₁ (limits qs qsl b) P.chooseShape (c := 0)
      (fun _ => Nat.zero_le _) w hw).1
  tag_lt z hz := by
    rw [support_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact P.tag_lt _ (cut_safe C₁ (limits qs qsl b) P.chooseShape (c := 0)
      (fun _ => Nat.zero_le _) w hw).1

omit [Fintype K] [SampleableType K] in
/-- A first-stage query adds exactly its charge to each of the two key logs. -/
theorem firstLogs (t : (A1Spec K Yt Dg MB yb Msg).Domain)
    (s : ASt (vp := vp) K Yt Dg MB Msg)
    (w : (A1Spec K Yt Dg MB yb Msg).Range t × ASt (vp := vp) K Yt Dg MB Msg)
    (hw : w ∈ support ((a1Impl K Yt Dg MB yb Msg t).run s)) :
    w.2.2.logP.length = s.2.logP.length + (if IsA1Prf K Yt Dg MB yb Msg t then 1 else 0) ∧
    w.2.2.logM.length = s.2.logM.length + (if IsA1PrfMsg K Yt Dg MB yb Msg t then 1 else 0) := by
  rcases t with k | u | u
  · simp only [a1Impl, StateT.run_lift, support_bind, support_pure, Set.mem_iUnion,
      Set.mem_singleton_iff] at hw
    obtain ⟨_, _, rfl⟩ := hw
    simp [IsA1Prf, IsA1PrfMsg]
  · simp only [a1Impl, StateT.run_mk, support_map, Set.mem_image] at hw
    obtain ⟨_, _, rfl⟩ := hw
    simp [IsA1Prf, IsA1PrfMsg]
  · simp only [a1Impl, StateT.run_mk, support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rcases u with x | x
    · obtain ⟨h₁, h₂, -⟩ := kAns_inl_step x s.2 hv
      exact ⟨h₁, h₂⟩
    · obtain ⟨h₁, h₂, -⟩ := kAns_inr_step x s.2 hv
      exact ⟨h₁, h₂⟩

omit [Fintype K] [SampleableType K] in
theorem stopped_residual (P : Plan K Yt Dg MB yb Msg L) (qs qsl b : ℕ) :
    Residual (stopped P qs qsl b) b := by
  intro z hz
  let init : ASt (vp := vp) K Yt Dg MB Msg := (GSt.init K Yt Dg MB Msg, KSt.init K Yt MB)
  let Λ := limits qs qsl b
  let imp := a1Impl K Yt Dg MB yb Msg
  change z ∈ support ((simulateQ imp (pack <$> cut C₁ Λ P.chooseShape 0)).run init) at hz
  rw [simulateQ_map, StateT.run_map, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h := (cut_safe C₁ Λ P.chooseShape (c := 0) (fun _ => Nat.zero_le _) _
    (mem_support_of_mem_support_simulateQ_run _ _ _ hw)).2
  have hp := cut_log C₁ Λ P.chooseShape imp .prf (fun s => s.2.logP.length)
    (fun t s z h => (firstLogs t s z h).1) 0 init rfl w hw
  have hm := cut_log C₁ Λ P.chooseShape imp .prfMsg (fun s => s.2.logM.length)
    (fun t s z h => (firstLogs t s z h).2) 0 init rfl w hw
  refine ⟨b - w.1.2 .prf, b - w.1.2 .prfMsg, ?_, ?_, ?_, ?_⟩
  · exact (Nat.add_le_add_right hp.ge _).trans (Nat.add_sub_of_le (h .prf)).le
  · exact (Nat.add_le_add_right hm.ge _).trans (Nat.add_sub_of_le (h .prfMsg)).le
  · intro pk
    apply (isQueryBoundP_map_iff _ _ _).mpr
    exact cut_bound C₂ Λ _ w.1.2 .prf _ (fun _ => Iff.rfl)
  · intro pk
    apply (isQueryBoundP_map_iff _ _ _).mpr
    exact cut_bound C₂ Λ _ w.1.2 .prfMsg _ (fun _ => Iff.rfl)

end ShrincsSecurity.Ideal.Pathwise
end
