module

public import ShrincsSecurity.Ideal.Extend.TheoremAll

/-!
Counted and stopped finite oracle computations. A single call can
advance multiple counters. Stopping returns a result from the current
subtree to preserve support requirements.
-/

@[expose] public section

set_option autoImplicit false
open OracleComp OracleSpec ENNReal
open scoped Classical
namespace ShrincsSecurity.Ideal.Pathwise

variable {J ι α σ : Type} {spec : OracleSpec ι}
    (cost : J → ι → Prop) [∀ j, DecidablePred (cost j)]

def tick (c : J → ℕ) (t : ι) : J → ℕ := fun j =>
  c j + if cost j t then 1 else 0

theorem tick_mono (c : J → ℕ) (t : ι) : c ≤ tick cost c t := fun _ => Nat.le_add_right _ _

/-- Follow every query, recording cumulative counts as an extra output. -/
def meter (P : OracleComp spec α) : (J → ℕ) → OracleComp spec (α × (J → ℕ)) :=
  OracleComp.construct (C := fun _ => (J → ℕ) → OracleComp spec (α × (J → ℕ)))
    (fun x c => pure (x,c))
    (fun t _ ih c => liftM (spec.query t) >>= fun u => ih u (tick cost c t)) P

theorem meter_pure (x : α) (c : J → ℕ) :
    meter cost (pure x : OracleComp spec α) c = pure (x,c) := by
  rw [meter, construct_pure]

theorem meter_ask (t : ι) (k : spec t → OracleComp spec α) (c : J → ℕ) :
    meter cost (liftM (spec.query t) >>= k) c =
      (liftM (spec.query t) >>= fun u => meter cost (k u) (tick cost c t)) := by
  unfold meter
  rw [construct_query_bind]

theorem forget (P : OracleComp spec α) (c : J → ℕ) :
    Prod.fst <$> meter cost P c = P := by
  induction P using OracleComp.inductionOn generalizing c with
  | pure x => rw [meter_pure, map_pure]
  | query_bind t k ih => simp only [meter_ask, map_bind, ih]

theorem grows (P : OracleComp spec α) (c : J → ℕ) :
    ∀ z ∈ support (meter cost P c), c ≤ z.2 := by
  induction P using OracleComp.inductionOn generalizing c with
  | pure x =>
    intro z hz
    simp only [meter_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz.symm ▸ le_rfl
  | query_bind t k ih =>
    intro z hz
    simp only [meter_ask, support_bind, Set.mem_iUnion] at hz
    obtain ⟨u, _, h⟩ := hz
    exact (tick_mono cost c t).trans (ih u _ z h)

variable [∀ t, Nonempty (spec.Range t)]

/-- An arbitrary result in the original subtree. This is used only if a
query would exceed at least one cap. No further calls are issued there. -/
noncomputable def pick (P : OracleComp spec α) : α :=
  Classical.choose (OracleComp.support_nonempty P)

theorem pick_mem (P : OracleComp spec α) : pick P ∈ support P :=
  Classical.choose_spec (OracleComp.support_nonempty P)

noncomputable def cut (L : J → ℕ) (P : OracleComp spec α) :
    (J → ℕ) → OracleComp spec (α × (J → ℕ)) :=
  OracleComp.construct (C := fun _ => (J → ℕ) → OracleComp spec (α × (J → ℕ)))
    (fun x c => pure (x,c))
    (fun t k ih c =>
      if tick cost c t ≤ L then
        liftM (spec.query t) >>= fun u => ih u (tick cost c t)
      else pure (pick (liftM (spec.query t) >>= k),c)) P

theorem cut_pure (L : J → ℕ) (x : α) (c : J → ℕ) :
    cut cost L (pure x : OracleComp spec α) c = pure (x,c) := by
  rw [cut, construct_pure]

theorem cut_ask (L : J → ℕ) (t : ι) (k : spec t → OracleComp spec α) (c : J → ℕ) :
    cut cost L (liftM (spec.query t) >>= k) c =
      if tick cost c t ≤ L then
        liftM (spec.query t) >>= fun u => cut cost L (k u) (tick cost c t)
      else pure (pick (liftM (spec.query t) >>= k),c) := by
  unfold cut
  rw [construct_query_bind]

theorem cut_safe (L : J → ℕ) (P : OracleComp spec α) {c : J → ℕ} (hc : c ≤ L) :
    ∀ z ∈ support (cut cost L P c), z.1 ∈ support P ∧ z.2 ≤ L := by
  induction P using OracleComp.inductionOn generalizing c with
  | pure x =>
    intro z hz
    simp only [cut_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨by simp, hc⟩
  | query_bind t k ih =>
    intro z hz
    rw [cut_ask] at hz
    split at hz
    · rename_i h
      rw [support_bind] at hz ⊢
      simp only [Set.mem_iUnion] at hz
      obtain ⟨u, hu, hz⟩ := hz
      obtain ⟨hx, hL⟩ := ih u h z hz
      exact ⟨Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu,hx⟩⟩, hL⟩
    · simp only [support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨pick_mem _, hc⟩

theorem cut_bound (L : J → ℕ) (P : OracleComp spec α) (c : J → ℕ) (j : J)
    (p : ι → Prop) [DecidablePred p] (h : ∀ t, p t ↔ cost j t) :
    (cut cost L P c).IsQueryBoundP p (L j - c j) := by
  induction P using OracleComp.inductionOn generalizing c with
  | pure x => rw [cut_pure]; exact isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    rw [cut_ask]
    split
    · rename_i he
      have le := he j
      rw [isQueryBoundP_query_bind_iff]
      simp only [tick] at le
      constructor
      · by_cases ht : p t
        · right
          rw [ite_eq_left ((h t).mp ht)] at le
          omega
        · exact .inl ht
      · intro u
        apply (ih u (tick cost c t)).mono
        simp only [tick]
        by_cases ht : p t
        · rw [ite_eq_left ht, ite_eq_left ((h t).mp ht)]
          omega
        · rw [ite_eq_right ht, ite_eq_right (mt (h t).mpr ht), add_zero]
    · exact isQueryBoundP_pure _ _ _

/-- Synchronization with an existing log in the handler, including at stopping. -/
theorem cut_log (L : J → ℕ) (P : OracleComp spec α)
    (impl : QueryImpl spec (StateT σ ProbComp)) (j : J) (len : σ → ℕ)
    (step : ∀ t s, ∀ z ∈ support ((impl t).run s),
      len z.2 = len s + if cost j t then 1 else 0)
    (c : J → ℕ) (s : σ) (hc : c j = len s) :
    ∀ z ∈ support ((simulateQ impl (cut cost L P c)).run s), z.1.2 j = len z.2 := by
  induction P using OracleComp.inductionOn generalizing c s with
  | pure x =>
    intro z hz
    simp only [cut_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst z
    exact hc
  | query_bind t k ih =>
    intro z hz
    rw [cut_ask] at hz
    split at hz
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, support_bind,
        Set.mem_iUnion] at hz
      obtain ⟨w,hw,hz⟩ := hz
      apply ih w.1 _ w.2 _ z hz
      rw [tick, step t s w hw, hc]
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact hc

/-- The stopped procedure dominates any score from the original procedure
which awards nothing when the counts are too high. The continuation may
inspect the whole final handler state. -/
theorem cut_dominates {β γ : Type} (L : J → ℕ) (P : OracleComp spec α)
    (impl : QueryImpl spec (StateT σ ProbComp)) (c : J → ℕ) (s : σ)
    (F : (α × (J → ℕ)) × σ → ProbComp β) (G : (α × (J → ℕ)) × σ → ProbComp γ)
    (p : β → Prop) (q : γ → Prop)
    (hz : ∀ z, ¬ z.1.2 ≤ L → Pr{let u ← F z}[p u] = 0)
    (h : ∀ z, Pr{let u ← F z}[p u] ≤ Pr{let v ← G z}[q v]) :
    Pr{let u ← (simulateQ impl (meter cost P c)).run s >>= F}[p u] ≤
      Pr{let v ← (simulateQ impl (cut cost L P c)).run s >>= G}[q v] := by
  induction P using OracleComp.inductionOn generalizing c s with
  | pure x =>
    simp only [meter_pure, cut_pure, simulateQ_pure, StateT.run_pure, pure_bind]
    exact h _
  | query_bind t k ih =>
    rw [meter_ask, cut_ask]
    split
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      exact prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun w _ => ih w.1 _ w.2
    · rename_i hover
      refine (prEvent_bind_le_of_forall_le_of_support _ _ _ (ε := 0) ?_).trans zero_le
      intro z hmem
      apply le_of_eq
      apply hz
      intro hfits
      have hh := mem_support_of_mem_support_simulateQ_run _ _ _ hmem
      simp only [support_bind, Set.mem_iUnion] at hh
      obtain ⟨u, _, hu⟩ := hh
      exact hover ((grows cost _ _ _ hu).trans hfits)

end ShrincsSecurity.Ideal.Pathwise
end
