module

public import ShrincsSecurity.Ideal.ClassicalDspr.Avoid
public import ShrincsSecurity.Ideal.Games.Tcr

/-!
At the end of the challenge stage, only the challenge input has been
read in each accepted row. Each further query can expose at most one
more input. The invariant holds for all targets simultaneously.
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

open Finset
variable {T X Y : Type} [DecidableEq T] [DecidableEq X] [DecidableEq Y]
abbrev Tab (T X Y : Type) := Table Unit (T × X) Y
abbrev Log (T Y : Type) := List (T × Y) × List T

/-- The message alphabet and output alphabet are both Y. A target at (t,m)
has been read. The set S consists of distinct unread alternative cells. -/
def Ready [Fintype Y] (emb : Y → X) (tbl : Tab T X Y) (t : T) (m : Y) (q : ℕ) : Prop :=
  (∃ y, tbl ((), t, emb m) = some y) ∧
    ∃ S : Finset (T × X), Fintype.card Y ≤ S.card + q + 1 ∧
      ∀ d ∈ S, tbl ((),d) = none ∧ ∃ x, m ≠ x ∧ d = (t, emb x)

/-- Stronger invariant at the end of the first stage. Any entry already
sampled either belongs to a collection row or is a challenge cell. -/
def Clean (emb : Y → X) (tbl : Tab T X Y) (s : Log T Y) : Prop :=
  (∀ e ∈ s.1, (∃ y, tbl ((), e.1, emb e.2) = some y) ∧
    ∀ x, e.2 ≠ x → tbl ((),e.1,emb x) = none) ∧
  (∀ t, (∀ e ∈ s.1, e.1 ≠ t) → t ∉ s.2 → ∀ x, tbl ((),t,x) = none)

omit [DecidableEq T] [DecidableEq X] [DecidableEq Y] in
theorem cleaned {emb : Y → X} : Clean (T := T) emb (fun _ => none) ([],[]) := by
  simp [Clean]

variable [Fintype Y]

theorem clean_ready {emb : Y → X} (hinj : Function.Injective emb) {tbl : Tab T X Y}
    {s : Log T Y} (hs : Clean emb tbl s) {t m} (hm : (t,m) ∈ s.1) :
    Ready emb tbl t m 0 := by
  obtain ⟨h,h'⟩ := hs.1 _ hm
  let g := fun x => (t,emb x)
  have hg : Function.Injective g := fun _ _ eq => hinj (congrArg Prod.snd eq)
  refine ⟨h, (univ.erase m).image g, ?_, ?_⟩
  · rw [card_image_of_injective _ hg, card_erase_of_mem (mem_univ _), card_univ]
    omega
  · intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have hn := (mem_erase.mp hx).1.symm
    exact ⟨h' x hn, x, hn, rfl⟩

omit [DecidableEq Y] in
/-- A read can remove at most one alternative from S, including repeated
reads, other rows and queries outside the message encoding. -/
theorem advance {emb : Y → X} {tbl : Tab T X Y} {t m q} (h : Ready emb tbl t m q)
    (d : Unit × T × X) (v : Y × Tab T X Y) (fresh : ProbComp Y)
    (hv : v ∈ support (lazyStep fresh tbl d)) : Ready emb v.2 t m (q+1) := by
  rcases d with ⟨⟨⟩,d⟩
  obtain ⟨⟨y,hy⟩,S,hs,hm⟩ := h
  have unchanged : ∀ b, tbl ((),b) = some y ∨ b ≠ d → v.2 ((),b) = tbl ((),b) := by
    intro b hb
    simp only [lazyStep] at hv
    split at hv
    · simp only [support_pure, Set.mem_singleton_iff] at hv
      subst v
      rfl
    · rename_i ha
      rw [support_map] at hv
      obtain ⟨_,_,rfl⟩ := hv
      have hn : b ≠ d := by
        intro e
        subst b
        exact hb.elim (fun h => by rw [ha] at h; contradiction) (fun h => h rfl)
      exact Function.update_of_ne (fun e => hn (congrArg Prod.snd e)) _ _
  refine ⟨⟨y,(unchanged _ (.inl hy)).trans hy⟩, S.erase d, ?_, ?_⟩
  · by_cases hd : d ∈ S
    · rw [card_erase_of_mem hd]; omega
    · rw [erase_eq_of_notMem hd]; omega
  · intro b hb
    obtain ⟨hne, hmem⟩ := mem_erase.mp hb
    rw [unchanged b (.inr hne)]
    exact hm b hmem

variable [SampleableType Y]

omit [DecidableEq Y] in
theorem keep_ready {emb : Y → X} {t m q k} {tbl : Tab T X Y}
    (h : Ready emb tbl t m k) {α : Type}
    (P : OracleComp (unifSpec + ROSpec Unit (T × X) Y) α)
    (hq : P.IsQueryBoundP (SmTcrExcl.IsRO₂Query Unit T X) q) :
    ∀ v ∈ support ((simulateQ roImpl₀ P).run tbl), Ready emb v.2 t m (k+q) := by
  induction P using OracleComp.inductionOn generalizing tbl k q with
  | pure x =>
    intro v hv
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hv
    subst v
    obtain ⟨a,S,hS,hb⟩ := h
    exact ⟨a,S,by omega,hb⟩
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    intro v hv
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,support_bind,
      Set.mem_iUnion] at hv
    obtain ⟨w,hw,hv⟩ := hv
    rcases i with n | d
    · simp [roImpl₀, coinImpl_run] at hw
      obtain ⟨u,rfl⟩ := hw
      exact ih u h (hq.2 u) v hv
    · have hp : 0 < q := hq.1.resolve_left (not_not.mpr trivial)
      have hd := advance h d w ($ᵗ Y) hw
      rw [show k+q = (k+1)+(q-1) by omega]
      exact ih w.1 hd (hq.2 w.1) v hv

section First
omit [Fintype Y]

omit [DecidableEq Y] in
theorem cell {tbl : Tab T X Y} (d : T × X) {v : Y × Tab T X Y}
    (hv : v ∈ support (lazyStep ($ᵗ Y) tbl ((),d))) :
    v.2 ((),d) = some v.1 ∧ ∀ b, b ≠ d → v.2 ((),b) = tbl ((),b) := by
  rw [lazyStep] at hv
  split at hv
  · rename_i he
    simp only [support_pure,Set.mem_singleton_iff] at hv
    subst v
    exact ⟨he,fun _ _ => rfl⟩
  · rw [support_map] at hv
    obtain ⟨a,_,rfl⟩ := hv
    exact ⟨Function.update_self _ _ _, fun b h => Function.update_of_ne
      (show ((),b) ≠ ((),d) from fun e => h (congrArg Prod.snd e)) _ _⟩

omit [DecidableEq Y] in
theorem add_target {emb : Y → X} (hinj : Function.Injective emb) {tbl : Tab T X Y}
    {s : Log T Y} (h : Clean emb tbl s) (t : T) (m : Y)
    (h₁ : ∀ e ∈ s.1, e.1 ≠ t) (h₂ : t ∉ s.2) {v : Y × Tab T X Y}
    (hv : v ∈ support (lazyStep ($ᵗ Y) tbl ((),t,emb m))) :
    Clean emb v.2 (s.1 ++ [(t,m)], s.2) := by
  obtain ⟨he,hu⟩ := cell _ hv
  constructor
  · intro e hm
    rcases List.mem_append.mp hm with ha | ha
    · have hx (a : X) := hu (e.1,a) (fun eq => h₁ e ha (congrArg Prod.fst eq))
      simp only [hx]
      exact h.1 _ ha
    · obtain rfl := List.mem_singleton.mp ha
      refine ⟨⟨_,he⟩, fun x hx => ?_⟩
      exact (hu _ (fun eq => hx (hinj (congrArg Prod.snd eq.symm)))).trans (h.2 t h₁ h₂ _)
  · intro a ha hb b
    have hne : t ≠ a := ha (t,m) (by simp)
    exact (hu _ (fun eq => hne (congrArg Prod.fst eq.symm))).trans
      (h.2 a (fun e hm => ha e (List.mem_append_left _ hm)) hb b)

omit [DecidableEq Y] in
theorem add_helper {emb : Y → X} {tbl : Tab T X Y} {s : Log T Y}
    (h : Clean emb tbl s) (t : T) (x : X)
    (h₁ : ∀ e ∈ s.1, e.1 ≠ t) {v : Y × Tab T X Y}
    (hv : v ∈ support (lazyStep ($ᵗ Y) tbl ((),t,x))) :
    Clean emb v.2 (s.1,t :: s.2) := by
  obtain ⟨_,hu⟩ := cell _ hv
  constructor
  · intro e hm
    have hx (a : X) := hu (e.1,a) (fun eq => h₁ e hm (congrArg Prod.fst eq))
    simp only [hx]
    exact h.1 _ hm
  · intro a ha hb b
    have hne : a ≠ t := fun eq => hb (List.mem_cons.mpr (.inl eq))
    exact (hu _ (fun eq => hne (congrArg Prod.fst eq))).trans
      (h.2 a ha (fun hh => hb (List.mem_cons_of_mem _ hh)) b)

abbrev firstSpec (T X Y : Type) :=
  unifSpec + (ROSpec Unit (T × X) Y + (SMTCRSpec T Y Y + CollSpec T X Y))

abbrev iface (emb : Y → X) (p : ℕ) :
    Interface (T × X) Y (SMTCRSpec T Y Y + CollSpec T X Y) (Log T Y) (ℕ × Y) :=
  collInterface (smtcrInterface emb p) (smtcrReservation p)

theorem first_step {emb : Y → X} (hinj : Function.Injective emb) (p : ℕ)
    (i : (firstSpec T X Y).Domain) (hi : ¬ IsROQuery Unit (T × X) i)
    (s : Tab T X Y × Log T Y) (hs : Clean emb s.1 s.2) (v : _)
    (hv : v ∈ support ((phase1₀ (iface emb p) () i).run s)) :
    Clean emb v.2.1 v.2.2 := by
  rcases i with n | d | ⟨t,m⟩ | ⟨t,x⟩
  · simp [phase1₀,coinImpl_run] at hv
    obtain ⟨_,rfl⟩ := hv
    exact hs
  · exact (hi trivial).elim
  · simp only [phase1₀, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, sigmaStep,
      StateT.run_mk, iface, collInterface, collChal, smtcrInterface, smtcrChal,
      smtcrReservation,support_map,Set.mem_image] at hv
    split_ifs at hv with h₁ h₂
    · simp [simulateQ_pure] at hv
      subst v
      exact hs
    · simp [simulateQ_pure] at hv
      subst v
      exact hs
    · simp only [simulateQ_map, StateT.run_map, sliceQuery, simulateQ_spec_query,
        sliceImpl₀, QueryImpl.add_apply_inr, StateT.run_mk, support_map, Set.mem_image] at hv
      simp [List.any_eq_true] at h₁
      simp [smtcrRefused, List.any_eq_true] at h₂
      obtain ⟨_, ⟨_, ⟨w,hw,rfl⟩,rfl⟩,rfl⟩ := hv
      refine add_target hinj hs t m ?_ h₁ hw
      rintro ⟨t',y⟩ hy eq
      exact h₂.2 y (show (t,y) ∈ _ by change t' = t at eq; rwa [← eq])
  · simp only [phase1₀, QueryImpl.add_apply_inr, sigmaStep, StateT.run_mk,
      iface, collInterface, collEval, support_map,Set.mem_image] at hv
    obtain ⟨z,hz,rfl⟩ := hv
    split at hz
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact hs
    · rename_i h
      simp only [simulateQ_map, StateT.run_map, simulateQ_spec_query, sliceImpl₀,
        QueryImpl.add_apply_inr, StateT.run_mk, support_map, Set.mem_image] at hz
      simp [smtcrReservation, List.any_eq_true] at h
      obtain ⟨w,hw,rfl⟩ := hz
      refine add_helper hs t x ?_ hw
      rintro ⟨t',y⟩ hy eq
      exact h y (show (t,y) ∈ _ by change t' = t at eq; rwa [← eq])

theorem first_clean {emb : Y → X} (hinj : Function.Injective emb) (p : ℕ)
    {α : Type} (P : OracleComp (firstSpec T X Y) α)
    (hq : P.IsQueryBoundP (IsROQuery Unit (T × X)) 0)
    (s : Tab T X Y × Log T Y) (hs : Clean emb s.1 s.2) :
    ∀ z ∈ support ((simulateQ (phase1₀ (iface emb p) ()) P).run s),
      Clean emb z.2.1 z.2.2 := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact hs
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    have hi := hq.1.resolve_right (by omega)
    intro z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,Set.mem_iUnion] at hz
    obtain ⟨u,hu,h⟩ := hz
    exact ih u.1 (by simpa only [ite_eq_right hi] using hq.2 u.1) u.2
      (first_step hinj p i hi s hs u hu) z h

end First

end ShrincsSecurity.Ideal.ClassicalDspr
end
