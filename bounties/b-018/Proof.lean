import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Invariant preserved by every vote step.
  have step : ∀ (q q' : Proposal) (v : Bool × Pubkey × Int),
      q.approved.Nodup → q.rejected.Nodup →
      (∀ k, k ∈ q.approved → k ∉ q.rejected) →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (if v.1 then proposalApprove ms q v.2.1 v.2.2
       else proposalReject ms q v.2.1 v.2.2) = .ok q' →
      q'.approved.Nodup ∧ q'.rejected.Nodup ∧
        (∀ k, k ∈ q'.approved → k ∉ q'.rejected) ∧
        (∀ k ∈ q'.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, q'.status = .approved t → ms.threshold ≤ q'.approved.length) := by
    intro q q' v hndA hndR hdisj hperm h
    by_cases hv : v.1 = true
    · rw [ite_eq_left hv] at h
      obtain ⟨h1, h2, h3⟩ :=
        LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj h
      refine ⟨h1, h2, h3, ?_, fun t ht =>
        LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold ms q q' v.2.1 v.2.2 t h ht⟩
      have hvote : ms.memberHasPermission v.2.1 .vote = true :=
        (LeanMultisig.Model.Proofs.proposalApprove_requires_vote ms q q' v.2.1 v.2.2 h).2
      -- permission: approved' is insertKeySorted of the voter into approved
      have hmem : ∀ k ∈ q'.approved, k = v.2.1 ∨ k ∈ q.approved := by
        intro k hk
        unfold proposalApprove at h
        split at h; · cases h
        split at h; · cases h
        cases hst : q.status with
        | active _ =>
            rw [hst] at h
            dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h
            dsimp only at hk
            exact (LeanMultisig.Model.Proofs.mem_insertKeySorted v.2.1 k q.approved).mp hk
        | _ => rw [hst] at h; cases h
      intro k hk
      cases hmem k hk with
      | inl hkm => subst hkm; exact hvote
      | inr hkq => exact hperm k hkq
    · rw [ite_eq_right hv] at h
      obtain ⟨h1, h2, h3⟩ :=
        LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup ms q q' v.2.1 v.2.2 hndA hndR hdisj h
      have hchar : q'.approved = removeKey v.2.1 q.approved ∧
          (∀ t, q'.status = .approved t → False) := by
        clear h1 h2 h3
        unfold proposalReject at h
        split at h; · cases h
        split at h; · cases h
        cases hst : q.status with
        | active _ =>
            rw [hst] at h
            dsimp only at h
            split at h; · cases h
            split at h; · cases h
            cases h
            refine ⟨rfl, ?_⟩
            intro t ht
            dsimp only at ht
            split at ht
            · cases ht
            · cases ht
        | _ => rw [hst] at h; cases h
      refine ⟨h1, h2, h3, ?_, fun t ht => absurd ht (hchar.2 t)⟩
      intro k hk
      rw [hchar.1] at hk
      exact hperm k (LeanMultisig.Model.Proofs.mem_removeKey_imp v.2.1 k q.approved hk)
  -- Induction over the vote list.
  have key : ∀ (vs : List (Bool × Pubkey × Int)) (q qf : Proposal),
      q.approved.Nodup → q.rejected.Nodup →
      (∀ k, k ∈ q.approved → k ∉ q.rejected) →
      (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) →
      (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length) →
      vs.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2
        else proposalReject ms q v.2.1 v.2.2) q = .ok qf →
      qf.approved.Nodup ∧
        (∀ k ∈ qf.approved, ms.memberHasPermission k .vote = true) ∧
        (∀ t, qf.status = .approved t → ms.threshold ≤ qf.approved.length) := by
    intro vs
    induction vs with
    | nil =>
        intro q qf hndA _ _ hperm hthr hrun
        simp [List.foldlM] at hrun
        cases hrun
        exact ⟨hndA, hperm, hthr⟩
    | cons v vs ih =>
        intro q qf hndA hndR hdisj hperm _ hrun
        simp only [List.foldlM_cons] at hrun
        cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
            else proposalReject ms q v.2.1 v.2.2) with
        | error e => rw [hstep] at hrun; cases hrun
        | ok q' =>
            simp only [hstep] at hrun
            obtain ⟨h1, h2, h3, h4, h5⟩ := step q q' v hndA hndR hdisj hperm hstep
            exact ih q' qf h1 h2 h3 h4 h5 hrun
  -- Initial proposal: empty approved/rejected, Active status.
  have hp0 : p0.approved = [] ∧ p0.rejected = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hnd, hperm, hthr⟩ := key votes p0 p
    (by rw [hp0.1]; exact List.nodup_nil)
    (by rw [hp0.2.1]; exact List.nodup_nil)
    (by rw [hp0.1]; simp)
    (by rw [hp0.1]; simp)
    (by intro t ht; rw [hp0.2.2] at ht; cases ht)
    hrun
  exact ⟨hnd, hperm, hthr ts happ⟩
