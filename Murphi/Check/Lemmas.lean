import Murphi.Check.Explore

/-!
# Correctness of the explorer

When it finishes within its bound, `TransitionSystem.explore` decides the
properties of `Program.lean`: a result `ok k` means the system is safe (and
deadlock-free, if deadlocks were checked) with `k` reachable states and every
cover hit, `notHit m` that it is safe but cover `m` is not hit, and every error
it reports is an error of the system. An `incomplete` result says nothing.
-/

namespace Murphi.TransitionSystem

variable {M : TransitionSystem} {deadlock : Bool} {n : Nat}

/-! ## The definitions as formulas -/

theorem EndsOk.iff {α : Type} {e : Except Err α} :
    EndsOk e ↔ (∃ a, e = .ok a) ∨ e = .error .assumption := by
  constructor
  · rintro (a | _) <;> simp
  · rintro (⟨a, rfl⟩ | rfl)
    · exact .ok a
    · exact .assume

theorem StartOk.iff {st : StartInst} :
    M.StartOk st ↔ (∃ s, st.init = .ok s ∧ ∃ b, assumptionsHold s M.assumptions = .ok b) ∨
      st.init = .error .assumption := by
  constructor
  · rintro (@⟨s, hs, hb⟩ | hs)
    · exact .inl ⟨s, hs, hb⟩
    · exact .inr hs
  · rintro (⟨s, hs, hb⟩ | hs)
    · exact .init hs hb
    · exact .assume hs

theorem Step.iff {s s' : Store} :
    M.Step s s' ↔ M.Fires s s' ∧ assumptionsHold s' M.assumptions = .ok true :=
  ⟨fun h => ⟨h.fires, h.assumed⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ## The parts of a step -/

theorem initStates_ok {sts : List StartInst} {l : List Store} (h : M.initStates sts = .ok l) :
    (∀ st ∈ sts, M.StartOk st) ∧
    ∀ s, s ∈ l ↔ ∃ st ∈ sts, st.init = .ok s ∧ assumptionsHold s M.assumptions = .ok true := by
  induction sts generalizing l with
  | nil => simp_all [initStates, pure, Except.pure]
  | cons st sts ih =>
    unfold initStates at h
    split at h
    · rename_i s hs
      split at h
      · rename_i ha
        obtain ⟨l', hl', rfl⟩ : ∃ l', M.initStates sts = .ok l' ∧ s :: l' = l := by
          simpa [Except.map_eq_ok] using h
        obtain ⟨ih₁, ih₂⟩ := ih hl'
        refine ⟨fun st' hst' => ?_, fun x => ?_⟩
        · rcases List.mem_cons.mp hst' with rfl | hst'
          · exact .init hs ⟨true, ha⟩
          · exact ih₁ _ hst'
        · simp only [List.mem_cons, ih₂, exists_eq_or_imp, hs, Except.ok.injEq]
          grind
      · rename_i ha
        obtain ⟨ih₁, ih₂⟩ := ih h
        refine ⟨fun st' hst' => ?_, fun x => ?_⟩
        · rcases List.mem_cons.mp hst' with rfl | hst'
          · exact .init hs ⟨false, ha⟩
          · exact ih₁ _ hst'
        · simp only [ih₂, List.mem_cons, exists_eq_or_imp, hs, Except.ok.injEq]
          grind
      · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hs
      obtain ⟨ih₁, ih₂⟩ := ih h
      refine ⟨fun st' hst' => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hst' with rfl | hst'
        · exact .assume hs
        · exact ih₁ _ hst'
      · simp [ih₂, hs]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem initStates_error {sts : List StartInst} {f : Failure} (h : M.initStates sts = .error f) :
    f ≠ .deadlock ∧ ∃ st ∈ sts, ¬ M.StartOk st := by
  induction sts with
  | nil => simp [initStates, pure, Except.pure] at h
  | cons st sts ih =>
    have tail : M.initStates sts = .error f → f ≠ .deadlock ∧ ∃ st' ∈ st :: sts, ¬ M.StartOk st' :=
      fun h' => by
        obtain ⟨hf, st', hmem, hst'⟩ := ih h'
        exact ⟨hf, st', List.mem_cons_of_mem _ hmem, hst'⟩
    unfold initStates at h
    split at h
    · rename_i s hs
      split at h
      · apply tail
        cases h' : M.initStates sts <;> simp_all [Functor.map, Except.map]
      · exact tail h
      · rename_i name e ha
        simp [throw, throwThe, MonadExceptOf.throw] at h
        subst h
        exact ⟨by simp, st, List.mem_cons_self .., by simp [StartOk.iff, hs, ha]⟩
    · exact tail h
    · rename_i e hs hne
      simp [throw, throwThe, MonadExceptOf.throw] at h
      subst h
      exact ⟨by simp, st, List.mem_cons_self .., by simp_all [StartOk.iff]⟩

theorem checkInvariants_ok {s : Store} {is : List InvInst} (h : checkInvariants s is = .ok ()) :
    ∀ i ∈ is, i.holds.run s = .ok true := by
  induction is with
  | nil => simp
  | cons i is ih =>
    unfold checkInvariants at h
    split at h
    · rename_i hi
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact ih h j hj
    all_goals simp [throw, throwThe, MonadExceptOf.throw] at h

theorem checkInvariants_error {s : Store} {is : List InvInst} {f : Failure}
    (h : checkInvariants s is = .error f) : f ≠ .deadlock ∧ ∃ i ∈ is, i.holds.run s ≠ .ok true := by
  induction is with
  | nil => simp [checkInvariants, pure, Except.pure] at h
  | cons i is ih =>
    unfold checkInvariants at h
    split at h
    · obtain ⟨hf, j, hj, hj'⟩ := ih h
      exact ⟨hf, j, List.mem_cons_of_mem _ hj, hj'⟩
    all_goals
      rename_i hi
      simp [throw, throwThe, MonadExceptOf.throw] at h
      subst h
      exact ⟨by simp, i, List.mem_cons_self .., by simp [hi]⟩

theorem checkProperties_ok {s : Store} {cs : List InvInst} (h : checkProperties s cs = .ok ()) :
    ∀ c ∈ cs, ∃ b, c.holds.run s = .ok b := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    unfold checkProperties at h
    split at h
    · rename_i b hc
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨b, hc⟩
      · exact ih h d hd
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem checkProperties_error {s : Store} {cs : List InvInst} {f : Failure}
    (h : checkProperties s cs = .error f) : f ≠ .deadlock ∧ ∃ c ∈ cs, ∀ b, c.holds.run s ≠ .ok b := by
  induction cs with
  | nil => simp [checkProperties, pure, Except.pure] at h
  | cons c cs ih =>
    unfold checkProperties at h
    split at h
    · obtain ⟨hf, d, hd, hd'⟩ := ih h
      exact ⟨hf, d, List.mem_cons_of_mem _ hd, hd'⟩
    · rename_i e hc
      simp [throw, throwThe, MonadExceptOf.throw] at h
      subst h
      exact ⟨by simp, c, List.mem_cons_self .., by simp [hc]⟩

theorem successors_ok {s : Store} {rs : List RuleInst} {l : List Store}
    (h : successors s rs = .ok l) :
    (∀ r ∈ rs, RuleOkAt r s) ∧
    ∀ s', s' ∈ l ↔ ∃ r ∈ rs, r.guard.run s = .ok true ∧ r.action.run s = .ok ((), s') := by
  induction rs generalizing l with
  | nil => simp_all [successors, pure, Except.pure]
  | cons r rs ih =>
    unfold successors at h
    split at h
    · rename_i hg
      obtain ⟨ih₁, ih₂⟩ := ih h
      refine ⟨fun r' hr' => ?_, fun x => by simp [ih₂, hg]⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨hg ▸ .assume, by simp [hg]⟩
      · exact ih₁ _ hr'
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hg
      obtain ⟨ih₁, ih₂⟩ := ih h
      refine ⟨fun r' hr' => ?_, fun x => by simp [ih₂, hg]⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨hg ▸ .ok false, by simp [hg]⟩
      · exact ih₁ _ hr'
    · rename_i hg
      split at h
      · rename_i s' ha
        obtain ⟨l', hl', rfl⟩ : ∃ l', successors s rs = .ok l' ∧ s' :: l' = l := by
          simpa [Except.map_eq_ok] using h
        obtain ⟨ih₁, ih₂⟩ := ih hl'
        refine ⟨fun r' hr' => ?_, fun x => by simp [ih₂, hg, ha, eq_comm]⟩
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨hg ▸ .ok true, fun _ => ha ▸ .ok _⟩
        · exact ih₁ _ hr'
      · rename_i ha
        obtain ⟨ih₁, ih₂⟩ := ih h
        refine ⟨fun r' hr' => ?_, fun x => by simp [ih₂, hg, ha]⟩
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨hg ▸ .ok true, fun _ => ha ▸ .assume⟩
        · exact ih₁ _ hr'
      · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem successors_error {s : Store} {rs : List RuleInst} {f : Failure}
    (h : successors s rs = .error f) :
    f ≠ .deadlock ∧ ∃ r ∈ rs,
      ((∀ b, r.guard.run s ≠ .ok b) ∧ r.guard.run s ≠ .error .assumption) ∨
      (r.guard.run s = .ok true ∧ (∀ s', r.action.run s ≠ .ok ((), s')) ∧
        r.action.run s ≠ .error .assumption) := by
  induction rs with
  | nil => simp [successors, pure, Except.pure] at h
  | cons r rs ih =>
    have tail : successors s rs = .error f → f ≠ .deadlock ∧ ∃ r' ∈ r :: rs,
        ((∀ b, r'.guard.run s ≠ .ok b) ∧ r'.guard.run s ≠ .error .assumption) ∨
        (r'.guard.run s = .ok true ∧ (∀ s', r'.action.run s ≠ .ok ((), s')) ∧
          r'.action.run s ≠ .error .assumption) := fun h' => by
      obtain ⟨hf, r', hr', h'⟩ := ih h'
      exact ⟨hf, r', List.mem_cons_of_mem _ hr', h'⟩
    unfold successors at h
    split at h
    · exact tail h
    · rename_i e hne hg
      simp [throw, throwThe, MonadExceptOf.throw] at h
      subst h
      exact ⟨by simp, r, List.mem_cons_self .., .inl (by simp_all)⟩
    · exact tail h
    · rename_i hg
      split at h
      · apply tail
        cases h' : successors s rs <;> simp_all [Functor.map, Except.map]
      · exact tail h
      · rename_i e hne ha
        simp [throw, throwThe, MonadExceptOf.throw] at h
        subst h
        exact ⟨by simp, r, List.mem_cons_self .., .inr ⟨hg, by simp_all⟩⟩

theorem filterAssumed_ok {ss l : List Store} (h : M.filterAssumed ss = .ok l) :
    (∀ s ∈ ss, ∃ b, assumptionsHold s M.assumptions = .ok b) ∧
    ∀ s, s ∈ l ↔ s ∈ ss ∧ assumptionsHold s M.assumptions = .ok true := by
  induction ss generalizing l with
  | nil => simp_all [filterAssumed, pure, Except.pure]
  | cons s ss ih =>
    unfold filterAssumed at h
    split at h
    · rename_i ha
      obtain ⟨l', hl', rfl⟩ : ∃ l', M.filterAssumed ss = .ok l' ∧ s :: l' = l := by
        simpa [Except.map_eq_ok] using h
      obtain ⟨ih₁, ih₂⟩ := ih hl'
      refine ⟨fun x hx => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨true, ha⟩
        · exact ih₁ x hx
      · simp only [List.mem_cons, ih₂]
        grind
    · rename_i ha
      obtain ⟨ih₁, ih₂⟩ := ih h
      refine ⟨fun x hx => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨false, ha⟩
        · exact ih₁ x hx
      · simp only [List.mem_cons, ih₂]
        grind
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem filterAssumed_error {ss : List Store} {f : Failure} (h : M.filterAssumed ss = .error f) :
    f ≠ .deadlock ∧ ∃ s ∈ ss, ∀ b, assumptionsHold s M.assumptions ≠ .ok b := by
  induction ss with
  | nil => simp [filterAssumed, pure, Except.pure] at h
  | cons s ss ih =>
    have tail : M.filterAssumed ss = .error f →
        f ≠ .deadlock ∧ ∃ x ∈ s :: ss, ∀ b, assumptionsHold x M.assumptions ≠ .ok b := fun h' => by
      obtain ⟨hf, x, hx, hx'⟩ := ih h'
      exact ⟨hf, x, List.mem_cons_of_mem _ hx, hx'⟩
    unfold filterAssumed at h
    split at h
    · apply tail
      cases h' : M.filterAssumed ss <;> simp_all [Functor.map, Except.map]
    · exact tail h
    · rename_i name e ha
      simp [throw, throwThe, MonadExceptOf.throw] at h
      subst h
      exact ⟨by simp, s, List.mem_cons_self .., by simp [ha]⟩

theorem expand_ok {s : Store} {succs kept : List Store} (h : M.expand s = .ok (succs, kept)) :
    M.NoErrorAt s ∧ (∀ s', s' ∈ succs ↔ M.Fires s s') ∧ ∀ s', s' ∈ kept ↔ M.Step s s' := by
  obtain ⟨_, hi, h⟩ := Except.bind_eq_ok.mp h
  obtain ⟨_, hc, h⟩ := Except.bind_eq_ok.mp h
  obtain ⟨succs', hs, h⟩ := Except.bind_eq_ok.mp h
  obtain ⟨kept', hk, h⟩ := Except.bind_eq_ok.mp h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hs₁, hs₂⟩ := successors_ok hs
  obtain ⟨hk₁, hk₂⟩ := filterAssumed_ok hk
  have hfires : ∀ s', s' ∈ succs' ↔ M.Fires s s' := fun s' => by simp [hs₂, Fires]
  exact ⟨⟨checkInvariants_ok hi, checkProperties_ok hc, hs₁, fun s' h' => hk₁ s' ((hfires s').mpr h')⟩,
    hfires, fun s' => by simp [hk₂, hfires, Step.iff]⟩

theorem expand_error {s : Store} {f : Failure} (h : M.expand s = .error f) :
    f ≠ .deadlock ∧ ¬ M.NoErrorAt s := by
  unfold expand at h
  cases hi : checkInvariants s M.invariants with
  | error e =>
    simp [hi, bind, Except.bind] at h
    subst h
    obtain ⟨hf, i, hi, hi'⟩ := checkInvariants_error hi
    exact ⟨hf, fun hno => hi' (hno.invariants i hi)⟩
  | ok _ =>
  cases hc : checkProperties s (M.covers ++ M.liveness) with
  | error e =>
    simp [hi, hc, bind, Except.bind] at h
    subst h
    obtain ⟨hf, c, hc, hc'⟩ := checkProperties_error hc
    refine ⟨hf, fun hno => ?_⟩
    obtain ⟨b, hb⟩ := hno.properties c hc
    exact hc' b hb
  | ok _ =>
    cases hs : successors s M.rules with
    | error e =>
      simp [hi, hc, hs, bind, Except.bind] at h
      subst h
      obtain ⟨hf, r, hr, hr'⟩ := successors_error hs
      refine ⟨hf, fun hno => ?_⟩
      obtain ⟨hg, ha⟩ := hno.rules r hr
      rcases hr' with ⟨hg', hga⟩ | ⟨hg', ha', haa⟩
      · rcases EndsOk.iff.mp hg with ⟨b, hb⟩ | hb
        · exact hg' b hb
        · exact hga hb
      · rcases EndsOk.iff.mp (ha hg') with ⟨⟨_, s'⟩, hs'⟩ | hs'
        · exact ha' s' hs'
        · exact haa hs'
    | ok succs =>
      cases hk : M.filterAssumed succs with
      | error e =>
        simp [hi, hc, hs, hk, bind, Except.bind] at h
        subst h
        obtain ⟨hf, s', hs', hs''⟩ := filterAssumed_error hk
        refine ⟨hf, fun hno => ?_⟩
        obtain ⟨b, hb⟩ := hno.assumptions s' (by simpa [Fires] using ((successors_ok hs).2 s').mp hs')
        exact hs'' b hb
      | ok kept => simp [hi, hc, hs, hk, bind, Except.bind, pure, Except.pure] at h

/-! ## The search -/

theorem mem_enqueue_fst {seen queue ss : List Store} {x : Store} :
    x ∈ (enqueue seen queue ss).1 ↔ x ∈ seen ∨ x ∈ ss := by
  induction ss generalizing seen queue with
  | nil => simp [enqueue]
  | cons s ss ih =>
    unfold enqueue
    split <;> simp only [ih, List.mem_cons] <;> grind

theorem mem_enqueue_snd {seen queue ss : List Store} {x : Store} :
    x ∈ (enqueue seen queue ss).2 ↔ x ∈ queue ∨ (x ∈ ss ∧ x ∉ seen) := by
  induction ss generalizing seen queue with
  | nil => simp [enqueue]
  | cons s ss ih =>
    unfold enqueue
    split <;> simp only [ih, List.mem_cons, List.mem_append] <;> grind

theorem nodup_enqueue_fst {seen queue ss : List Store} (h : seen.Nodup) :
    (enqueue seen queue ss).1.Nodup := by
  induction ss generalizing seen queue with
  | nil => simpa [enqueue]
  | cons s ss ih =>
    unfold enqueue
    split
    · exact ih h
    · exact ih (List.nodup_cons.mpr ⟨by assumption, h⟩)

theorem nodup_enqueue_snd {seen queue ss : List Store} (hq : queue.Nodup)
    (hsub : ∀ x ∈ queue, x ∈ seen) : (enqueue seen queue ss).2.Nodup := by
  induction ss generalizing seen queue with
  | nil => simpa [enqueue]
  | cons s ss ih =>
    unfold enqueue
    split
    · exact ih hq hsub
    · rename_i hs
      apply ih
      · exact List.nodup_append.mpr ⟨hq, by simp, by grind⟩
      · grind

/-- What `bfs` maintains: the states seen are distinct and reachable, and include
the initial states and the queue. Those not in the queue any more have been
expanded: they have no error, their successors have been seen, and they are not
deadlocked if deadlocks are checked. -/
structure Inv (M : TransitionSystem) (deadlock : Bool) (seen queue : List Store) : Prop where
  nodup : seen.Nodup
  queue_nodup : queue.Nodup
  queue_seen : ∀ s ∈ queue, s ∈ seen
  reachable : ∀ s ∈ seen, M.Reachable s
  start : ∀ st ∈ M.startstates, ∀ s, st.init = .ok s →
    assumptionsHold s M.assumptions = .ok true → s ∈ seen
  expanded : ∀ s ∈ seen, s ∉ queue →
    M.NoErrorAt s ∧ (∀ s', M.Step s s' → s' ∈ seen) ∧ (deadlock = true → ∃ s', M.Fires s s' ∧ s' ≠ s)

theorem Inv.init {inits : List Store} (h : M.initStates M.startstates = .ok inits) :
    Inv M deadlock (enqueue [] [] inits).1 (enqueue [] [] inits).2 := by
  obtain ⟨_, hinits⟩ := initStates_ok h
  refine ⟨nodup_enqueue_fst .nil, nodup_enqueue_snd .nil (by simp), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp_all [mem_enqueue_fst, mem_enqueue_snd]
  · intro x hx
    obtain ⟨st, hst, hx, ha⟩ := (hinits x).mp (by simpa [mem_enqueue_fst] using hx)
    exact .start hst hx ha
  · intro st hst s hs ha
    simpa [mem_enqueue_fst] using (hinits s).mpr ⟨st, hst, hs, ha⟩
  · intro x hx hq
    simp_all [mem_enqueue_fst, mem_enqueue_snd]

theorem Inv.step {seen queue succs kept : List Store} {s : Store}
    (hinv : Inv M deadlock seen (s :: queue))
    (h : M.expand s = .ok (succs, kept)) (hd : ¬ (deadlock && succs.all (· == s)) = true) :
    Inv M deadlock (enqueue seen queue kept).1 (enqueue seen queue kept).2 := by
  obtain ⟨hno, hfires, hsuccs⟩ := expand_ok h
  have hs : s ∈ seen := hinv.queue_seen s (List.mem_cons_self ..)
  have hsq : s ∉ queue := (List.nodup_cons.mp hinv.queue_nodup).1
  refine ⟨nodup_enqueue_fst hinv.nodup,
    nodup_enqueue_snd (List.nodup_cons.mp hinv.queue_nodup).2 (fun x hx => hinv.queue_seen x (by simp [hx])),
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [mem_enqueue_snd] at hx
    rw [mem_enqueue_fst]
    rcases hx with hx | ⟨hx, _⟩
    · exact .inl (hinv.queue_seen x (by simp [hx]))
    · exact .inr hx
  · intro x hx
    rcases mem_enqueue_fst.mp hx with hx | hx
    · exact hinv.reachable x hx
    · exact .step (hinv.reachable s hs) ((hsuccs x).mp hx)
  · intro st hst x hx ha
    exact mem_enqueue_fst.mpr (.inl (hinv.start st hst x hx ha))
  · intro x hx hq
    rw [mem_enqueue_snd, not_or, not_and, Classical.not_not] at hq
    by_cases hxs : x = s
    · subst hxs
      refine ⟨hno, fun s' hs' => mem_enqueue_fst.mpr (.inr ((hsuccs s').mpr hs')), fun hdl => ?_⟩
      simp only [hdl, Bool.true_and, List.all_eq_true, beq_iff_eq] at hd
      obtain ⟨s', hs', hne⟩ : ∃ s' ∈ succs, s' ≠ x := Classical.byContradiction fun hc =>
        hd fun s' hs' => Classical.byContradiction fun hne => hc ⟨s', hs', hne⟩
      exact ⟨s', (hfires s').mp hs', hne⟩
    · have hxseen : x ∈ seen := by
        rcases mem_enqueue_fst.mp hx with hx | hx
        · exact hx
        · exact hq.2 hx
      obtain ⟨hno', hstep, hdl⟩ := hinv.expanded x hxseen (by simp [hxs, hq.1])
      exact ⟨hno', fun s' hs' => mem_enqueue_fst.mpr (.inl (hstep s' hs')), hdl⟩

theorem bfs_ok {fuel : Nat} {seen queue seen' : List Store} (hinv : Inv M deadlock seen queue)
    (h : M.bfs deadlock fuel seen queue = .ok seen') : Inv M deadlock seen' [] := by
  induction fuel generalizing seen queue with
  | zero =>
    cases queue with
    | nil => simp [bfs] at h; exact h ▸ hinv
    | cons => simp [bfs] at h
  | succ fuel ih =>
    cases queue with
    | nil => simp [bfs] at h; exact h ▸ hinv
    | cons s queue =>
      unfold bfs at h
      split at h
      · simp at h
      · rename_i succs kept hexp
        split at h
        · simp at h
        · rename_i hd
          exact ih (hinv.step hexp hd) h

/-- `bfs` only stops early with an error or at its bound. -/
theorem bfs_error_cases {fuel : Nat} {seen queue : List Store} {r : CheckResult}
    (h : M.bfs deadlock fuel seen queue = .error r) :
    (∃ f s?, r = .error f s?) ∨ ∃ k, r = .incomplete k := by
  induction fuel generalizing seen queue with
  | zero =>
    cases queue with
    | nil => simp [bfs] at h
    | cons => simp [bfs] at h; exact .inr ⟨_, h.symm⟩
  | succ fuel ih =>
    cases queue with
    | nil => simp [bfs] at h
    | cons s queue =>
      unfold bfs at h
      split at h
      · simp at h; exact .inl ⟨_, _, h.symm⟩
      · split at h
        · simp at h; exact .inl ⟨_, _, h.symm⟩
        · exact ih h

theorem bfs_deadlock {fuel : Nat} {seen queue : List Store} {s? : Option Store}
    (hinv : Inv M deadlock seen queue)
    (h : M.bfs deadlock fuel seen queue = .error (.error .deadlock s?)) :
    ∃ s, s? = some s ∧ M.Reachable s ∧ ∀ s', M.Fires s s' → s' = s := by
  induction fuel generalizing seen queue with
  | zero => cases queue <;> simp [bfs] at h
  | succ fuel ih =>
    cases queue with
    | nil => simp [bfs] at h
    | cons s queue =>
      unfold bfs at h
      split at h
      · obtain ⟨hf, -⟩ := expand_error ‹_›
        simp at h
        exact absurd h.1 hf
      · rename_i succs kept hexp
        split at h
        · rename_i hd
          simp at h
          subst h
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hd
          exact ⟨s, rfl, hinv.reachable s (hinv.queue_seen s (List.mem_cons_self ..)),
            fun s' hs' => hd.2 s' (((expand_ok hexp).2.1 s').mpr hs')⟩
        · rename_i hd
          exact ih (hinv.step hexp hd) h

theorem bfs_error {fuel : Nat} {seen queue : List Store} {f : Failure} {s? : Option Store}
    (hinv : Inv M deadlock seen queue) (h : M.bfs deadlock fuel seen queue = .error (.error f s?))
    (hf : f ≠ .deadlock) : ∃ s, s? = some s ∧ M.Reachable s ∧ ¬ M.NoErrorAt s := by
  induction fuel generalizing seen queue with
  | zero => cases queue <;> simp [bfs] at h
  | succ fuel ih =>
    cases queue with
    | nil => simp [bfs] at h
    | cons s queue =>
      unfold bfs at h
      split at h
      · rename_i hexp
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨s, rfl, hinv.reachable s (hinv.queue_seen s (List.mem_cons_self ..)),
          (expand_error hexp).2⟩
      · rename_i succs kept hexp
        split at h
        · simp at h
          exact absurd h.1.symm hf
        · rename_i hd
          exact ih (hinv.step hexp hd) h

/-- With an empty queue, every reachable state has been seen. -/
theorem Inv.reachable_mem {seen : List Store} (hinv : Inv M deadlock seen []) {s : Store}
    (h : M.Reachable s) : s ∈ seen := by
  induction h with
  | start hst hs ha => exact hinv.start _ hst _ hs ha
  | step _ hstep ih => exact (hinv.expanded _ ih (by simp)).2.1 _ hstep

/-! ## Covers -/

theorem isOkTrue_iff {ε : Type} {x : Except ε Bool} : isOkTrue x = true ↔ x = .ok true := by
  cases x with
  | error => simp [isOkTrue]
  | ok b => cases b <;> simp [isOkTrue]

/-- Over all reachable states, `hits` are the covers that are hit. -/
theorem mem_hits {states : List Store} (hstates : ∀ s, s ∈ states ↔ M.Reachable s) {m : String} :
    m ∈ M.hits states ↔ M.Hit m := by
  unfold hits
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, hstates]
  constructor
  · rintro (⟨st, hst, hm⟩ | ⟨s, hs, ⟨c, ⟨hc, hh⟩, rfl⟩ | ⟨r, hr, hm⟩⟩)
    · rcases hstart : st.start with e | ⟨ms, s⟩
      · simp [hstart] at hm
      · by_cases ha : isOkTrue (assumptionsHold s M.assumptions) = true
        · simp only [hstart, ha, ite_true] at hm
          exact .start hst hstart (isOkTrue_iff.mp ha) hm
        · simp [hstart, ha] at hm
    · exact .global hc rfl hs (isOkTrue_iff.mp hh)
    · by_cases hg : isOkTrue (r.guard.run s) = true
      · rcases hrun : r.run.run s with e | ⟨ms, s'⟩
        · simp [hg, hrun] at hm
        · by_cases ha : isOkTrue (assumptionsHold s' M.assumptions) = true
          · simp only [hg, hrun, ha, ite_true] at hm
            exact .step hs ⟨hr, isOkTrue_iff.mp hg, hrun, isOkTrue_iff.mp ha⟩ hm
          · simp [hg, hrun, ha] at hm
      · simp [hg] at hm
  · intro h
    cases h with
    | global hc hn hs hh =>
      subst hn
      exact .inr ⟨_, hs, .inl ⟨_, ⟨hc, isOkTrue_iff.mpr hh⟩, rfl⟩⟩
    | start hst hstart ha hm => exact .inl ⟨_, hst, by simp [hstart, isOkTrue_iff.mpr ha, hm]⟩
    | @step r _ _ _ hs hstep hm =>
      obtain ⟨hr, hg, hrun, ha⟩ := hstep
      exact .inr ⟨_, hs, .inr ⟨r, hr,
        by simp [isOkTrue_iff.mpr hg, hrun, isOkTrue_iff.mpr ha, hm]⟩⟩

/-! ## Liveness -/

theorem keptSuccs_step {s s' : Store} (h : s' ∈ M.keptSuccs s) : M.Step s s' := by
  unfold keptSuccs at h
  cases hexp : M.expand s with
  | error f => simp [hexp] at h
  | ok r =>
    obtain ⟨succs, kept⟩ := r
    simp only [hexp] at h
    exact ((expand_ok hexp).2.2 s').mp h

theorem step_keptSuccs {s s' : Store} (hno : M.NoErrorAt s) (h : M.Step s s') :
    s' ∈ M.keptSuccs s := by
  unfold keptSuccs
  cases hexp : M.expand s with
  | error f => exact absurd hno (expand_error hexp).2
  | ok r =>
    obtain ⟨succs, kept⟩ := r
    exact ((expand_ok hexp).2.2 s').mpr h

/-- The states `reaching` adds can reach the set it starts from. -/
theorem reaching_sound {l : InvInst} {states set result : List Store} {fuel : Nat}
    (hset : ∀ s ∈ set, M.CanReach l s) (h : M.reaching states fuel set = some result) :
    ∀ s ∈ result, M.CanReach l s := by
  induction fuel generalizing set with
  | zero => simp [reaching] at h
  | succ fuel ih =>
    unfold reaching at h
    dsimp only at h
    split at h
    · simp at h; subst h; exact hset
    · refine ih (fun s hs => ?_) h
      rcases List.mem_append.mp hs with hs | hs
      · simp at hs
        obtain ⟨-, -, s', hs', hin⟩ := hs
        exact .step (keptSuccs_step hs') (hset s' hin)
      · exact hset s hs

/-- The result of `reaching` contains the set it starts from, and every state in
`states` with a step into it. -/
theorem reaching_closed {states set result : List Store} {fuel : Nat}
    (h : M.reaching states fuel set = some result) :
    (∀ s ∈ set, s ∈ result) ∧ ∀ s ∈ states, ∀ s' ∈ M.keptSuccs s, s' ∈ result → s ∈ result := by
  induction fuel generalizing set with
  | zero => simp [reaching] at h
  | succ fuel ih =>
    unfold reaching at h
    dsimp only at h
    split at h
    · rename_i hnew
      simp at h; subst h
      refine ⟨fun s hs => hs, fun s hs s' hs' hin => Classical.byContradiction fun hnot => ?_⟩
      have := List.filter_eq_nil_iff.mp (List.isEmpty_iff.mp hnew) s hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
      exact this ⟨hnot, s', hs', hin⟩
    · obtain ⟨h₁, h₂⟩ := ih h
      exact ⟨fun s hs => h₁ s (List.mem_append_right _ hs), h₂⟩

/-- With the reachable states and no errors in them, `reaching` from the states
satisfying `l` finds all states that can reach one. -/
theorem canReach_mem {l : InvInst} {states set : List Store} {fuel : Nat}
    (hstates : ∀ s, s ∈ states ↔ M.Reachable s) (hno : ∀ s, M.Reachable s → M.NoErrorAt s)
    (h : M.reaching states fuel (states.filter (isOkTrue <| l.holds.run ·)) = some set)
    {s : Store} (hs : M.Reachable s) (hc : M.CanReach l s) : s ∈ set := by
  obtain ⟨hinit, hclosed⟩ := reaching_closed h
  revert hs
  induction hc with
  | here hh =>
    intro hs
    exact hinit _ (List.mem_filter.mpr ⟨(hstates _).mpr hs, isOkTrue_iff.mpr hh⟩)
  | step hstep _ ih =>
    intro hs
    exact hclosed _ ((hstates _).mpr hs) _ (step_keptSuccs (hno _ hs) hstep) (ih (.step hs hstep))

theorem checkLive_ok {states : List Store} {ls : List InvInst} (h : M.checkLive states ls = .ok ()) :
    ∀ l ∈ ls, ∃ set, M.reaching states (states.length + 1)
      (states.filter (isOkTrue <| l.holds.run ·)) = some set ∧ ∀ s ∈ states, s ∈ set := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    unfold checkLive at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i set hset
      split at h
      · rename_i hall
        intro l' hl'
        rcases List.mem_cons.mp hl' with rfl | hl'
        · exact ⟨set, hset, by simpa using hall⟩
        · exact ih h l' hl'
      · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem checkLive_error {states : List Store} {ls : List InvInst} {r : CheckResult}
    (h : M.checkLive states ls = .error r) :
    (∃ k, r = .incomplete k) ∨ ∃ l ∈ ls, r = .notLive l.name ∧ ∃ set, M.reaching states
      (states.length + 1) (states.filter (isOkTrue <| l.holds.run ·)) = some set ∧
        ∃ s ∈ states, s ∉ set := by
  induction ls with
  | nil => simp [checkLive, pure, Except.pure] at h
  | cons l ls ih =>
    unfold checkLive at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
      exact .inl ⟨_, h.symm⟩
    · rename_i set hset
      split at h
      · rcases ih h with hk | ⟨l', hl', hr, hrest⟩
        · exact .inl hk
        · exact .inr ⟨l', List.mem_cons_of_mem _ hl', hr, hrest⟩
      · rename_i hall
        simp [throw, throwThe, MonadExceptOf.throw] at h
        subst h
        simp only [List.all_eq_true, decide_eq_true_eq] at hall
        obtain ⟨s, hs, hns⟩ : ∃ s ∈ states, s ∉ set := Classical.byContradiction fun hc =>
          hall fun s hs => Classical.byContradiction fun hns => hc ⟨s, hs, hns⟩
        exact .inr ⟨l, List.mem_cons_self .., rfl, set, hset, s, hs, hns⟩

/-! ## The results -/

theorem Inv.states {seen : List Store} (hinv : Inv M deadlock seen []) :
    ∀ s, s ∈ seen ↔ M.Reachable s :=
  fun _ => ⟨hinv.reachable _, hinv.reachable_mem⟩

theorem Inv.noError {seen : List Store} (hinv : Inv M deadlock seen []) :
    ∀ s, M.Reachable s → M.NoErrorAt s :=
  fun s hs => (hinv.expanded s (hinv.reachable_mem hs) (by simp)).1

theorem Inv.deadlockFree {seen : List Store} (hinv : Inv M deadlock seen []) :
    deadlock = true → M.DeadlockFree :=
  fun hd s hs => (hinv.expanded s (hinv.reachable_mem hs) (by simp)).2.2 hd

theorem finish_ne_error {states : List Store} {f : Failure} {s? : Option Store} :
    M.finish states ≠ .error f s? := by
  unfold finish
  split
  · simp
  · split
    · rename_i r hr
      rcases checkLive_error hr with ⟨k, rfl⟩ | ⟨l, -, rfl, -⟩ <;> simp
    · simp

/-- When the search ends with a result about the whole system, that is the
result of `finish` on the reachable states, and the system is safe. -/
theorem explore_finish {r : CheckResult} (h : M.explore deadlock n = r)
    (hr : ∀ f s?, r ≠ .error f s?) (hk : ∀ k, r ≠ .incomplete k) :
    (∀ st ∈ M.startstates, M.StartOk st) ∧ ∃ seen, Inv M deadlock seen [] ∧ M.finish seen = r := by
  unfold explore at h
  split at h
  · exact absurd h.symm (hr _ _)
  · rename_i inits hinits
    split at h
    · rename_i r' hb
      subst h
      rcases bfs_error_cases hb with ⟨f, s?, rfl⟩ | ⟨k, rfl⟩
      · exact absurd rfl (hr f s?)
      · exact absurd rfl (hk k)
    · rename_i states hb
      exact ⟨(initStates_ok hinits).1, states, bfs_ok (Inv.init (deadlock := deadlock) hinits) hb, h⟩

theorem explore_ok {k : Nat} (h : M.explore deadlock n = .ok k) :
    (∀ st ∈ M.startstates, M.StartOk st) ∧ ∃ seen, Inv M deadlock seen [] ∧ seen.length = k ∧
      (∀ m ∈ M.coverNames, m ∈ M.hits seen) ∧ M.checkLive seen M.liveness = .ok () := by
  obtain ⟨hst, seen, hinv, h⟩ := explore_finish h (by simp) (by simp)
  refine ⟨hst, seen, hinv, ?_⟩
  unfold finish at h
  split at h
  · simp at h
  · rename_i hm
    split at h
    · rename_i r hr
      subst h
      rcases checkLive_error hr with ⟨k, hk⟩ | ⟨l, -, hl, -⟩ <;> simp_all
    · rename_i hl
      simp at h
      exact ⟨h, fun m hm' => by simpa using List.find?_eq_none.mp hm m hm', hl⟩

theorem explore_ok_safe {k : Nat} (h : M.explore deadlock n = .ok k) : M.Safe := by
  obtain ⟨hst, seen, hinv, -⟩ := explore_ok h
  exact ⟨hst, hinv.noError⟩

theorem explore_ok_deadlockFree {k : Nat} (h : M.explore true n = .ok k) : M.DeadlockFree := by
  obtain ⟨-, seen, hinv, -⟩ := explore_ok h
  exact hinv.deadlockFree rfl

/-- `k` is the number of reachable states. -/
theorem explore_ok_states {k : Nat} (h : M.explore deadlock n = .ok k) :
    ∃ states : List Store, states.Nodup ∧ states.length = k ∧ ∀ s, s ∈ states ↔ M.Reachable s := by
  obtain ⟨-, seen, hinv, hk, -⟩ := explore_ok h
  exact ⟨seen, hinv.nodup, hk, hinv.states⟩

theorem explore_ok_coversHit {k : Nat} (h : M.explore deadlock n = .ok k) : M.CoversHit := by
  obtain ⟨-, seen, hinv, -, hhit, -⟩ := explore_ok h
  exact fun m hm => (mem_hits hinv.states).mp (hhit m hm)

theorem explore_ok_live {k : Nat} (h : M.explore deadlock n = .ok k) : M.Live := by
  obtain ⟨-, seen, hinv, -, -, hlive⟩ := explore_ok h
  intro l hl s hs
  obtain ⟨set, hset, hall⟩ := checkLive_ok hlive l hl
  exact reaching_sound (fun s hs => .here (isOkTrue_iff.mp (List.mem_filter.mp hs).2)) hset s
    (hall s ((hinv.states s).mpr hs))

/-- A cover reported as not hit is not hit, and there is no other error. -/
theorem explore_notHit {m : String} (h : M.explore deadlock n = .notHit m) :
    M.Safe ∧ (deadlock = true → M.DeadlockFree) ∧ m ∈ M.coverNames ∧ ¬ M.Hit m := by
  obtain ⟨hst, seen, hinv, h⟩ := explore_finish h (by simp) (by simp)
  unfold finish at h
  split at h
  · rename_i m' hm
    simp at h; subst h
    refine ⟨⟨hst, hinv.noError⟩, hinv.deadlockFree, List.mem_of_find?_eq_some hm,
      fun hhit => ?_⟩
    have := List.find?_some hm
    simp only [decide_eq_true_eq] at this
    exact this ((mem_hits hinv.states).mpr hhit)
  · split at h
    · rename_i r hr
      subst h
      rcases checkLive_error hr with ⟨k, hk⟩ | ⟨l, -, hl, -⟩ <;> simp_all
    · simp at h

/-- A liveness property reported as violated does not hold: some reachable
state cannot reach a state satisfying it. There is no other error, and every
cover is hit. -/
theorem explore_notLive {m : String} (h : M.explore deadlock n = .notLive m) :
    M.Safe ∧ (deadlock = true → M.DeadlockFree) ∧ M.CoversHit ∧
      ∃ l ∈ M.liveness, l.name = m ∧ ∃ s, M.Reachable s ∧ ¬ M.CanReach l s := by
  obtain ⟨hst, seen, hinv, h⟩ := explore_finish h (by simp) (by simp)
  unfold finish at h
  split at h
  · simp at h
  · rename_i hm
    split at h
    · rename_i r hr
      subst h
      rcases checkLive_error hr with ⟨k, hk⟩ | ⟨l, hl, hname, set, hset, s, hs, hns⟩
      · simp at hk
      · simp at hname
        refine ⟨⟨hst, hinv.noError⟩, hinv.deadlockFree,
          fun m' hm' => (mem_hits hinv.states).mp (by simpa using List.find?_eq_none.mp hm m' hm'),
          l, hl, hname.symm, s, (hinv.states s).mp hs, fun hc => hns ?_⟩
        exact canReach_mem hinv.states hinv.noError hset ((hinv.states s).mp hs) hc
    · simp at h

/-- A reported deadlock is in a reachable state, from which every rule that fires
leads back to the same state. -/
theorem explore_deadlock {s? : Option Store} (h : M.explore deadlock n = .error .deadlock s?) :
    ∃ s, s? = some s ∧ M.Reachable s ∧ ∀ s', M.Fires s s' → s' = s := by
  unfold explore at h
  split at h
  · rename_i f hinits
    simp at h
    exact absurd h.1 (initStates_error hinits).1
  · rename_i inits hinits
    split at h
    · subst h
      exact bfs_deadlock (Inv.init hinits) ‹_›
    · exact absurd h finish_ne_error

/-- Any other reported error is an error of the system: a startstate that fails,
or a reachable state with an error. -/
theorem explore_error {f : Failure} {s? : Option Store} (h : M.explore deadlock n = .error f s?)
    (hf : f ≠ .deadlock) :
    match s? with
    | none => ∃ st ∈ M.startstates, ¬ M.StartOk st
    | some s => M.Reachable s ∧ ¬ M.NoErrorAt s := by
  unfold explore at h
  split at h
  · rename_i hinits
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact (initStates_error hinits).2
  · rename_i inits hinits
    split at h
    · subst h
      obtain ⟨s, rfl, hs⟩ := bfs_error (Inv.init hinits) ‹_› hf
      exact hs
    · exact absurd h finish_ne_error

theorem explore_deadlock_not_deadlockFree {s? : Option Store}
    (h : M.explore deadlock n = .error .deadlock s?) : ¬ M.DeadlockFree := by
  obtain ⟨s, -, hs, hstep⟩ := explore_deadlock h
  intro hdf
  obtain ⟨s', hs', hne⟩ := hdf s hs
  exact hne (hstep s' hs')

theorem explore_error_not_safe {f : Failure} {s? : Option Store}
    (h : M.explore deadlock n = .error f s?) (hf : f ≠ .deadlock) : ¬ M.Safe := by
  have he := explore_error h hf
  intro ⟨hst, hno⟩
  split at he
  · obtain ⟨st, hmem, hst'⟩ := he
    exact hst' (hst st hmem)
  · exact he.2 (hno _ he.1)

end Murphi.TransitionSystem
