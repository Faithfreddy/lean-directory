import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  by_cases hn : state.readU64 input = 2
  · obtain ⟨after1, hnext⟩ : ∃ a, AccountView.nextCursor authority state = .ok a state :=
      ⟨_, AccountView.nextCursor_exact authority state⟩
    have hparse : Input.parse2 input state =
        .ok (Input.firstAccount input, authority,
          { ptr := after1 + 8, len := state.readU64 after1 },
          after1 + 8 + state.readU64 after1) state := by
      simp [Input.parse2, Input.numAccounts, rawLoadU64, SolanaM.require, hn, second, hnext,
        Input.skipAccounts, Bind.bind, SolanaM.bind, SolanaM.pure, Pure.pure]
    rw [SolanaM.runEntry] at accepted
    unfold Foundra.SpendQuota.entrypoint at accepted
    simp [Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
      SolanaM.pure, hn, hparse, AccountView.requireNonDup, AccountView.requireWritable,
      AccountView.isWritable, AccountView.requireSigner, AccountView.isSigner, requireKeyEq,
      pubkeyEq, AccountView.dataLen, loadU64, rawLoadU8, rawLoadU64, SolanaM.fail] at accepted
    by_cases hlen : state.readU64 after1 = 24 <;> simp [hlen, SolanaM.pure, SolanaM.fail] at accepted <;>
      try exact absurd accepted.1 (by decide)
    by_cases hnd1 : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker <;>
      simp [hnd1, SolanaM.pure, SolanaM.fail] at accepted <;> try exact absurd accepted.1 (by decide)
    by_cases hnd2 : state.readU8 authority = ABI.nonDupMarker <;>
      simp [hnd2, SolanaM.pure, SolanaM.fail] at accepted <;> try exact absurd accepted.1 (by decide)
    by_cases hw : state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) ≠ 0 <;>
      simp [hw, bne_iff_ne, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;> try exact absurd accepted.1 (by decide)
    by_cases hs : state.readU8 (authority + ABI.accIsSignerOffset) = 0 <;>
      simp [hs, SolanaM.pure, SolanaM.fail] at accepted <;> try exact absurd accepted.1 (by decide)
    by_cases ho0 : state.readU64 (Input.firstAccount input).ownerPtr =
        state.readU64 (after1 + 8 + 24) <;>
      simp [ho0, Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
      try exact absurd accepted.1 (by decide)
    by_cases ho1 : state.readU64 ((Input.firstAccount input).ownerPtr + 8) =
        state.readU64 (after1 + 8 + 24 + 8) <;>
      simp [ho1, Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
      try exact absurd accepted.1 (by decide)
    by_cases ho2 : state.readU64 ((Input.firstAccount input).ownerPtr + 16) =
        state.readU64 (after1 + 8 + 24 + 16) <;>
      simp [ho2, Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
      try exact absurd accepted.1 (by decide)
    by_cases ho3 : state.readU64 ((Input.firstAccount input).ownerPtr + 24) =
        state.readU64 (after1 + 8 + 24 + 24) <;>
      simp [ho3, beq_iff_eq, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
      try exact absurd accepted.1 (by decide)
    by_cases hdlen : state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) =
        Foundra.SpendQuota.quotaSize <;>
      simp [hdlen, SolanaM.pure, SolanaM.fail] at accepted <;>
      try exact absurd accepted.1 (by decide)
    by_cases hop1 : state.readU64 (after1 + 8) = 1
    · simp [hop1] at accepted
      unfold Foundra.SpendQuota.initializeQuota at accepted
      simp [AccountView.requireSigner, AccountView.isSigner, AccountView.readDataU64,
        AccountView.dataPtr, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require,
        SolanaM.pure, SolanaM.fail, initialized] at accepted
      have hinit : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
      by_cases hqs : state.readU8 (Input.firstAccount input + ABI.accIsSignerOffset) = 0 <;>
        simp [hqs, hinit, bne_iff_ne, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
        exact absurd accepted.1 (by decide)
    · by_cases hop2 : state.readU64 (after1 + 8) = 2
      · simp [hop1, hop2] at accepted
        unfold Foundra.SpendQuota.reserveQuota at accepted
        simp [AccountView.readDataU64, AccountView.dataPtr, rawLoadU64, Bind.bind, SolanaM.bind,
          SolanaM.require, SolanaM.pure, SolanaM.fail, initialized, requireKeyEq, pubkeyEq] at accepted
        have hinit : state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 := initialized
        simp [hinit, SolanaM.pure, SolanaM.fail] at accepted
        by_cases hk0 : state.readU64 (Input.firstAccount input + ABI.accDataOffset + authorityOffset) =
            state.readU64 (AccountView.keyPtr authority) <;>
          simp [hk0, Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
          try exact absurd accepted.1 (by decide)
        by_cases hk1 : state.readU64 (Input.firstAccount input + ABI.accDataOffset + authorityOffset + 8) =
            state.readU64 (AccountView.keyPtr authority + 8) <;>
          simp [hk1, Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
          try exact absurd accepted.1 (by decide)
        by_cases hk2 : state.readU64 (Input.firstAccount input + ABI.accDataOffset + authorityOffset + 16) =
            state.readU64 (AccountView.keyPtr authority + 16) <;>
          simp [hk2, Bind.bind, SolanaM.bind, rawLoadU64, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
          try exact absurd accepted.1 (by decide)
        by_cases hk3 : state.readU64 (Input.firstAccount input + ABI.accDataOffset + authorityOffset + 24) =
            state.readU64 (AccountView.keyPtr authority + 24) <;>
          simp [hk3, beq_iff_eq, Pure.pure, SolanaM.pure, SolanaM.fail] at accepted <;>
          try exact absurd accepted.1 (by decide)
        exact ⟨hs, by simp [readPubkey, AccountView.dataPtr, hk0, hk1, hk2, hk3]⟩
      · simp [hop1, hop2, SolanaM.fail] at accepted
        exact absurd accepted.1 (by decide)
  · simp [SolanaM.runEntry, Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64,
      Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.fail, hn] at accepted
    exact absurd accepted.1 (by decide)
