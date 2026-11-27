import Murphi.Check.Explore

/-!
# Correctness of the explorer

When it finishes within its bound, `TransitionSystem.explore` decides the
properties of `Program.lean`: a result `ok k` means the system is safe (and
deadlock-free, if deadlocks were checked) with `k` reachable states, and every
error it reports is an error of the system. An `incomplete` result says nothing.
-/

namespace Murphi.TransitionSystem

variable {M : TransitionSystem} {deadlock : Bool} {n : Nat}

/-! ## The parts of a step -/

theorem initStates_ok {sts : List StartInst} {l : List Store} (h : initStates sts = .ok l) :
    (∀ st ∈ sts, ∃ s, st.init = .ok s) ∧ ∀ s, s ∈ l ↔ ∃ st ∈ sts, st.init = .ok s := by
  induction sts generalizing l with
  | nil => simp_all [initStates, pure, Except.pure]
  | cons st sts ih =>
    unfold initStates at h
    split at h
    · rename_i s hs
      obtain ⟨l', hl', rfl⟩ : ∃ l', initStates sts = .ok l' ∧ s :: l' = l := by
        simpa [Except.map_eq_ok] using h
      obtain ⟨ih₁, ih₂⟩ := ih hl'
      refine ⟨fun st' hst' => ?_, fun x => ?_⟩
      · rcases List.mem_cons.mp hst' with rfl | hst'
        · exact ⟨s, hs⟩
        · exact ih₁ _ hst'
      · simp [ih₂, hs, eq_comm]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem initStates_error {sts : List StartInst} {f : Failure} (h : initStates sts = .error f) :
    f ≠ .deadlock ∧ ∃ st ∈ sts, ∀ s, st.init ≠ .ok s := by
  induction sts with
  | nil => simp [initStates, pure, Except.pure] at h
  | cons st sts ih =>
    unfold initStates at h
    split at h
    · obtain ⟨hf, st', hmem, hst'⟩ := ih (by
        cases h' : initStates sts <;> simp_all [bind, Except.bind, pure, Except.pure])
      exact ⟨hf, st', List.mem_cons_of_mem _ hmem, hst'⟩
    · rename_i e he
      simp [throw, throwThe, MonadExceptOf.throw] at h
      subst h
      exact ⟨by simp, st, List.mem_cons_self .., by simp [he]⟩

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

theorem successors_ok {s : Store} {rs : List RuleInst} {l : List Store}
    (h : successors s rs = .ok l) :
    (∀ r ∈ rs, (∃ b, r.guard.run s = .ok b) ∧
      (r.guard.run s = .ok true → ∃ s', r.action.run s = .ok ((), s'))) ∧
    ∀ s', s' ∈ l ↔ ∃ r ∈ rs, r.guard.run s = .ok true ∧ r.action.run s = .ok ((), s') := by
  induction rs generalizing l with
  | nil => simp_all [successors, pure, Except.pure]
  | cons r rs ih =>
    unfold successors at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    · rename_i hg
      obtain ⟨ih₁, ih₂⟩ := ih h
      refine ⟨fun r' hr' => ?_, fun x => by simp [ih₂, hg]⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact ⟨⟨false, hg⟩, by simp [hg]⟩
      · exact ih₁ _ hr'
    · rename_i hg
      split at h
      · rename_i s' ha
        obtain ⟨l', hl', rfl⟩ : ∃ l', successors s rs = .ok l' ∧ s' :: l' = l := by
          simpa [Except.map_eq_ok] using h
        obtain ⟨ih₁, ih₂⟩ := ih hl'
        refine ⟨fun r' hr' => ?_, fun x => by simp [ih₂, hg, ha, eq_comm]⟩
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨⟨true, hg⟩, fun _ => ⟨s', ha⟩⟩
        · exact ih₁ _ hr'
      · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem successors_error {s : Store} {rs : List RuleInst} {f : Failure}
    (h : successors s rs = .error f) :
    f ≠ .deadlock ∧ ∃ r ∈ rs, (∀ b, r.guard.run s ≠ .ok b) ∨
      (r.guard.run s = .ok true ∧ ∀ s', r.action.run s ≠ .ok ((), s')) := by
  induction rs with
  | nil => simp [successors, pure, Except.pure] at h
  | cons r rs ih =>
    have tail : successors s rs = .error f → f ≠ .deadlock ∧ ∃ r' ∈ r :: rs, (∀ b, r'.guard.run s ≠ .ok b) ∨
        (r'.guard.run s = .ok true ∧ ∀ s', r'.action.run s ≠ .ok ((), s')) := fun h' => by
      obtain ⟨hf, r', hr', h'⟩ := ih h'
      exact ⟨hf, r', List.mem_cons_of_mem _ hr', h'⟩
    unfold successors at h
    split at h
    · rename_i e hg
      simp [throw, throwThe, MonadExceptOf.throw] at h
      subst h
      exact ⟨by simp, r, List.mem_cons_self .., .inl (by simp [hg])⟩
    · exact tail h
    · rename_i hg
      split at h
      · apply tail
        cases h' : successors s rs <;> simp_all [Functor.map, Except.map]
      · rename_i e ha
        simp [throw, throwThe, MonadExceptOf.throw] at h
        subst h
        exact ⟨by simp, r, List.mem_cons_self .., .inr ⟨hg, by simp [ha]⟩⟩

theorem expand_ok {s : Store} {l : List Store} (h : M.expand s = .ok l) :
    M.NoErrorAt s ∧ ∀ s', s' ∈ l ↔ M.Step s s' := by
  obtain ⟨_, hi, hs⟩ := Except.bind_eq_ok.mp h
  obtain ⟨hs₁, hs₂⟩ := successors_ok hs
  exact ⟨⟨checkInvariants_ok hi, hs₁⟩, fun s' => by simp [hs₂, Step]⟩

theorem expand_error {s : Store} {f : Failure} (h : M.expand s = .error f) :
    f ≠ .deadlock ∧ ¬ M.NoErrorAt s := by
  unfold expand at h
  cases hi : checkInvariants s M.invariants with
  | error e =>
    simp [hi, bind, Except.bind] at h
    subst h
    obtain ⟨hf, i, hi, hi'⟩ := checkInvariants_error hi
    exact ⟨hf, fun hno => hi' (hno.1 i hi)⟩
  | ok _ =>
    simp [hi, bind, Except.bind] at h
    obtain ⟨hf, r, hr, hr'⟩ := successors_error h
    refine ⟨hf, fun hno => ?_⟩
    obtain ⟨⟨b, hb⟩, ha⟩ := hno.2 r hr
    rcases hr' with hg | ⟨hg, ha'⟩
    · exact hg b hb
    · obtain ⟨s', hs'⟩ := ha hg
      exact ha' s' hs'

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
  start : ∀ st ∈ M.startstates, ∀ s, st.init = .ok s → s ∈ seen
  expanded : ∀ s ∈ seen, s ∉ queue →
    M.NoErrorAt s ∧ (∀ s', M.Step s s' → s' ∈ seen) ∧ (deadlock = true → ∃ s', M.Step s s' ∧ s' ≠ s)

theorem Inv.init {inits : List Store} (h : initStates M.startstates = .ok inits) :
    Inv M deadlock (enqueue [] [] inits).1 (enqueue [] [] inits).2 := by
  obtain ⟨_, hinits⟩ := initStates_ok h
  refine ⟨nodup_enqueue_fst .nil, nodup_enqueue_snd .nil (by simp), ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp_all [mem_enqueue_fst, mem_enqueue_snd]
  · intro x hx
    obtain ⟨st, hst, hx⟩ := (hinits x).mp (by simpa [mem_enqueue_fst] using hx)
    exact .start hst hx
  · intro st hst s hs
    simpa [mem_enqueue_fst] using (hinits s).mpr ⟨st, hst, hs⟩
  · intro x hx hq
    simp_all [mem_enqueue_fst, mem_enqueue_snd]

theorem Inv.step {seen queue succs : List Store} {s : Store} (hinv : Inv M deadlock seen (s :: queue))
    (h : M.expand s = .ok succs) (hd : ¬ (deadlock && succs.all (· == s)) = true) :
    Inv M deadlock (enqueue seen queue succs).1 (enqueue seen queue succs).2 := by
  obtain ⟨hno, hsuccs⟩ := expand_ok h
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
  · intro st hst x hx
    exact mem_enqueue_fst.mpr (.inl (hinv.start st hst x hx))
  · intro x hx hq
    rw [mem_enqueue_snd, not_or, not_and, Classical.not_not] at hq
    by_cases hxs : x = s
    · subst hxs
      refine ⟨hno, fun s' hs' => mem_enqueue_fst.mpr (.inr ((hsuccs s').mpr hs')), fun hdl => ?_⟩
      simp only [hdl, Bool.true_and, List.all_eq_true, beq_iff_eq] at hd
      obtain ⟨s', hs', hne⟩ : ∃ s' ∈ succs, s' ≠ x := Classical.byContradiction fun hc =>
        hd fun s' hs' => Classical.byContradiction fun hne => hc ⟨s', hs', hne⟩
      exact ⟨s', (hsuccs s').mp hs', hne⟩
    · have hxseen : x ∈ seen := by
        rcases mem_enqueue_fst.mp hx with hx | hx
        · exact hx
        · exact hq.2 hx
      obtain ⟨hno', hstep, hdl⟩ := hinv.expanded x hxseen (by simp [hxs, hq.1])
      exact ⟨hno', fun s' hs' => mem_enqueue_fst.mpr (.inl (hstep s' hs')), hdl⟩

theorem bfs_ok {fuel k : Nat} {seen queue : List Store} (hinv : Inv M deadlock seen queue)
    (h : M.bfs deadlock fuel seen queue = .ok k) : ∃ seen', Inv M deadlock seen' [] ∧ seen'.length = k := by
  induction fuel generalizing seen queue with
  | zero =>
    cases queue with
    | nil => exact ⟨seen, hinv, by simpa [bfs] using h⟩
    | cons => simp [bfs] at h
  | succ fuel ih =>
    cases queue with
    | nil => exact ⟨seen, hinv, by simpa [bfs] using h⟩
    | cons s queue =>
      unfold bfs at h
      split at h
      · simp at h
      · rename_i succs hexp
        split at h
        · simp at h
        · rename_i hd
          exact ih (hinv.step hexp hd) h

theorem bfs_deadlock {fuel : Nat} {seen queue : List Store} {s? : Option Store}
    (hinv : Inv M deadlock seen queue) (h : M.bfs deadlock fuel seen queue = .error .deadlock s?) :
    ∃ s, s? = some s ∧ M.Reachable s ∧ ∀ s', M.Step s s' → s' = s := by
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
      · rename_i succs hexp
        split at h
        · rename_i hd
          simp at h
          subst h
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hd
          exact ⟨s, rfl, hinv.reachable s (hinv.queue_seen s (List.mem_cons_self ..)),
            fun s' hs' => hd.2 s' (((expand_ok hexp).2 s').mpr hs')⟩
        · rename_i hd
          exact ih (hinv.step hexp hd) h

theorem bfs_error {fuel : Nat} {seen queue : List Store} {f : Failure} {s? : Option Store}
    (hinv : Inv M deadlock seen queue) (h : M.bfs deadlock fuel seen queue = .error f s?)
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
      · rename_i succs hexp
        split at h
        · simp at h
          exact absurd h.1.symm hf
        · rename_i hd
          exact ih (hinv.step hexp hd) h

/-- With an empty queue, every reachable state has been seen. -/
theorem Inv.reachable_mem {seen : List Store} (hinv : Inv M deadlock seen []) {s : Store}
    (h : M.Reachable s) : s ∈ seen := by
  induction h with
  | start hst hs => exact hinv.start _ hst _ hs
  | step _ hstep ih => exact (hinv.expanded _ ih (by simp)).2.1 _ hstep

theorem explore_inv {k : Nat} (h : M.explore deadlock n = .ok k) :
    (∀ st ∈ M.startstates, ∃ s, st.init = .ok s) ∧
    ∃ seen, Inv M deadlock seen [] ∧ seen.length = k := by
  unfold explore at h
  split at h
  · simp at h
  · rename_i inits hinits
    exact ⟨(initStates_ok hinits).1, bfs_ok (Inv.init hinits) h⟩

/-! ## The results -/

theorem explore_ok_safe {k : Nat} (h : M.explore deadlock n = .ok k) : M.Safe := by
  obtain ⟨hst, seen, hinv, -⟩ := explore_inv h
  exact ⟨hst, fun s hs => (hinv.expanded s (hinv.reachable_mem hs) (by simp)).1⟩

theorem explore_ok_deadlockFree {k : Nat} (h : M.explore true n = .ok k) : M.DeadlockFree := by
  obtain ⟨-, seen, hinv, -⟩ := explore_inv h
  exact fun s hs => (hinv.expanded s (hinv.reachable_mem hs) (by simp)).2.2 rfl

/-- `k` is the number of reachable states. -/
theorem explore_ok_states {k : Nat} (h : M.explore deadlock n = .ok k) :
    ∃ states : List Store, states.Nodup ∧ states.length = k ∧ ∀ s, s ∈ states ↔ M.Reachable s := by
  obtain ⟨-, seen, hinv, hk⟩ := explore_inv h
  exact ⟨seen, hinv.nodup, hk, fun s => ⟨hinv.reachable s, hinv.reachable_mem⟩⟩

/-- A reported deadlock is in a reachable state, from which every rule that fires
leads back to the same state. -/
theorem explore_deadlock {s? : Option Store} (h : M.explore deadlock n = .error .deadlock s?) :
    ∃ s, s? = some s ∧ M.Reachable s ∧ ∀ s', M.Step s s' → s' = s := by
  unfold explore at h
  split at h
  · rename_i f hinits
    simp at h
    exact absurd h.1 (initStates_error hinits).1
  · rename_i inits hinits
    exact bfs_deadlock (Inv.init hinits) h

/-- Any other reported error is an error of the system: a startstate that fails,
or a reachable state with an error. -/
theorem explore_error {f : Failure} {s? : Option Store} (h : M.explore deadlock n = .error f s?)
    (hf : f ≠ .deadlock) :
    match s? with
    | none => ∃ st ∈ M.startstates, ∀ s, st.init ≠ .ok s
    | some s => M.Reachable s ∧ ¬ M.NoErrorAt s := by
  unfold explore at h
  split at h
  · rename_i hinits
    simp at h
    obtain ⟨rfl, rfl⟩ := h
    exact (initStates_error hinits).2
  · rename_i inits hinits
    obtain ⟨s, rfl, hs⟩ := bfs_error (Inv.init hinits) h hf
    exact hs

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
    obtain ⟨s, hs⟩ := hst st hmem
    exact hst' s hs
  · exact he.2 (hno _ he.1)

end Murphi.TransitionSystem
