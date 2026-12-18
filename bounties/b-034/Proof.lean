import LeanGuard

open LeanGuard

theorem decCompact_eq {bs : Bytes} {n : Nat} {r : Bytes}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  match bs with
  | [] => simp [decCompact] at h
  | b0 :: r0 =>
    by_cases hb : b0 < 0x80
    · have hb' : b0.toNat < 128 := hb
      simp [decCompact, hb] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [encCompact, hb']
    · have hb' : 128 ≤ b0.toNat := by
        have : ¬ b0.toNat < 128 := hb
        omega
      match r0 with
      | [] => simp [decCompact, hb] at h
      | b1 :: r1 =>
        by_cases hb1 : b1 < 0x80
        · have hb1' : b1.toNat < 128 := hb1
          by_cases hb1z : b1 = 0
          · simp [decCompact, hb, hb1z] at h
          · have hb1z' : b1.toNat ≠ 0 := by
              intro hz
              apply hb1z
              have : UInt8.ofNat b1.toNat = UInt8.ofNat 0 := by rw [hz]
              simpa using this
            simp [decCompact, hb, hb1, hb1z] at h
            obtain ⟨rfl, rfl⟩ := h
            have h0 : b0.toNat < 256 := UInt8.toNat_lt b0
            have hn1 : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hn2 : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            have e0 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128) = b0 := by
              have : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by omega
              rw [this]; simp
            have e1 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * b1.toNat) / 128) = b1 := by
              have : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by omega
              rw [this]; simp
            simp only [encCompact, hn1, hn2, ↓reduceIte, e0, e1, List.cons_append, List.nil_append]
        · have hb1' : 128 ≤ b1.toNat := by
            have : ¬ b1.toNat < 128 := hb1
            omega
          match r1 with
          | [] => simp [decCompact, hb, hb1] at h
          | b2 :: r2 =>
            by_cases hb2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, hb, hb1, hb2] at h
            · have hb2z : ¬ b2 = 0 := fun hz => hb2 (Or.inl hz)
              have hb2le : ¬ b2 > 3 := fun hz => hb2 (Or.inr hz)
              have hb2le' : b2.toNat ≤ 3 := by
                have : ¬ 3 < b2.toNat := hb2le
                omega
              have hb2z' : b2.toNat ≠ 0 := by
                intro hz
                apply hb2z
                have : UInt8.ofNat b2.toNat = UInt8.ofNat 0 := by rw [hz]
                simpa using this
              simp [decCompact, hb, hb1, hb2] at h
              obtain ⟨rfl, rfl⟩ := h
              have h0 : b0.toNat < 256 := UInt8.toNat_lt b0
              have h1 : b1.toNat < 256 := UInt8.toNat_lt b1
              have hn1 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) < 0x80 := by omega
              have hn2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) < 0x4000 := by omega
              have e0 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128) = b0 := by
                have : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128 = b0.toNat := by omega
                rw [this]; simp
              have e1 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128) = b1 := by
                have : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128 = b1.toNat := by omega
                rw [this]; simp
              have e2 : UInt8.ofNat ((b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384) = b2 := by
                have : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384 = b2.toNat := by omega
                rw [this]; simp
              simp only [encCompact, hn1, hn2, ↓reduceIte, e0, e1, e2, List.cons_append, List.nil_append]

theorem takeN_eq {w : Nat} {bs k r : Bytes} (h : takeN w bs = some (k, r)) :
    bs = k ++ r ∧ k.length = w := by
  by_cases hw : w ≤ bs.length
  · simp [takeN, hw] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · exact (List.take_append_drop w bs).symm
    · simp [List.length_take, hw]
  · simp [takeN, hw] at h

theorem readLE1_eq {bs r : Bytes} {n : Nat} (h : readLE 1 bs = some (n, r)) :
    bs = [UInt8.ofNat n] ++ r := by
  cases ht : takeN 1 bs with
  | none => simp [readLE, ht] at h
  | some p =>
    obtain ⟨k, r'⟩ := p
    simp [readLE, ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hklen⟩ := takeN_eq ht
    cases k with
    | nil => simp at hklen
    | cons x k' =>
      cases k' with
      | nil =>
        simp [decLE]
        rw [hbs]
        simp
      | cons y k'' => simp at hklen

theorem readKeys_eq : ∀ (n : Nat) (bs : Bytes) (ks : List Pubkey) (r : Bytes),
    readKeys n bs = some (ks, r) → bs = ks.flatten ++ r ∧ ks.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs ks r h
    simp [readKeys] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro bs ks r h
    cases ht : takeN 32 bs with
    | none => simp [readKeys, ht] at h
    | some p =>
      obtain ⟨k, r1⟩ := p
      cases hk : readKeys n r1 with
      | none => simp [readKeys, ht, hk] at h
      | some q =>
        obtain ⟨ks', r2⟩ := q
        simp [readKeys, ht, hk] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hbs, _⟩ := takeN_eq ht
        obtain ⟨hr1, hlen⟩ := ih r1 ks' r2 hk
        constructor
        · rw [hbs, hr1]; simp [List.append_assoc]
        · simp [hlen]

def encIx (ix : CIx) : Bytes :=
  [UInt8.ofNat ix.progIdx] ++ encCompact ix.accts.length ++
    ix.accts.map UInt8.ofNat ++ encCompact ix.data.length ++ ix.data

theorem readIx_eq {bs r : Bytes} {ix : CIx} (h : readIx bs = some (ix, r)) :
    bs = encIx ix ++ r := by
  cases h1 : readLE 1 bs with
  | none => simp [readIx, h1] at h
  | some p1 =>
    obtain ⟨p, r1⟩ := p1
    cases h2 : decCompact r1 with
    | none => simp [readIx, h1, h2] at h
    | some p2 =>
      obtain ⟨na, r2⟩ := p2
      cases h3 : takeN na r2 with
      | none => simp [readIx, h1, h2, h3] at h
      | some p3 =>
        obtain ⟨as, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [readIx, h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nd, r4⟩ := p4
          cases h5 : takeN nd r4 with
          | none => simp [readIx, h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨d, r5⟩ := p5
            simp [readIx, h1, h2, h3, h4, h5] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := readLE1_eq h1
            have e2 := decCompact_eq h2
            obtain ⟨e3, haslen⟩ := takeN_eq h3
            have e4 := decCompact_eq h4
            obtain ⟨e5, hdlen⟩ := takeN_eq h5
            have haccts : ∀ l : Bytes, (l.map UInt8.toNat).map UInt8.ofNat = l := by
              intro l
              induction l with
              | nil => rfl
              | cons x xs ih => simp [ih]
            have haccts := haccts as
            rw [e1, e2, e3, e4, e5]
            simp [encIx, haslen, hdlen, haccts, List.append_assoc]

theorem readIxs_eq : ∀ (n : Nat) (bs : Bytes) (ixs : List CIx) (r : Bytes),
    readIxs n bs = some (ixs, r) → bs = (ixs.map encIx).flatten ++ r ∧ ixs.length = n := by
  intro n
  induction n with
  | zero =>
    intro bs ixs r h
    simp [readIxs] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ n ih =>
    intro bs ixs r h
    cases h1 : readIx bs with
    | none => simp [readIxs, h1] at h
    | some p =>
      obtain ⟨ix, r1⟩ := p
      cases h2 : readIxs n r1 with
      | none => simp [readIxs, h1, h2] at h
      | some q =>
        obtain ⟨ixs', r2⟩ := q
        simp [readIxs, h1, h2] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 := readIx_eq h1
        obtain ⟨e2, hlen⟩ := ih r1 ixs' r2 h2
        constructor
        · rw [e1, e2]; simp [List.append_assoc]
        · simp [hlen]

theorem decodeBody_eq {bs r : Bytes} {header : Header} {keys : List Pubkey}
    {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (header, keys, bh, ixs, r)) :
    bs = [UInt8.ofNat header.numSig, UInt8.ofNat header.numROSigned,
        UInt8.ofNat header.numROUnsigned] ++ encCompact keys.length ++
      keys.flatten ++ bh ++ encCompact ixs.length ++ (ixs.map encIx).flatten ++ r := by
  cases h1 : readLE 1 bs with
  | none => simp [decodeBody, h1] at h
  | some p1 =>
    obtain ⟨s, r1⟩ := p1
    cases h2 : readLE 1 r1 with
    | none => simp [decodeBody, h1, h2] at h
    | some p2 =>
      obtain ⟨ros, r2⟩ := p2
      cases h3 : readLE 1 r2 with
      | none => simp [decodeBody, h1, h2, h3] at h
      | some p3 =>
        obtain ⟨rou, r3⟩ := p3
        cases h4 : decCompact r3 with
        | none => simp [decodeBody, h1, h2, h3, h4] at h
        | some p4 =>
          obtain ⟨nk, r4⟩ := p4
          cases h5 : readKeys nk r4 with
          | none => simp [decodeBody, h1, h2, h3, h4, h5] at h
          | some p5 =>
            obtain ⟨keys', r5⟩ := p5
            cases h6 : takeN 32 r5 with
            | none => simp [decodeBody, h1, h2, h3, h4, h5, h6] at h
            | some p6 =>
              obtain ⟨bh', r6⟩ := p6
              cases h7 : decCompact r6 with
              | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7] at h
              | some p7 =>
                obtain ⟨ni, r7⟩ := p7
                cases h8 : readIxs ni r7 with
                | none => simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                | some p8 =>
                  obtain ⟨ixs', r8⟩ := p8
                  simp [decodeBody, h1, h2, h3, h4, h5, h6, h7, h8] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have e1 := readLE1_eq h1
                  have e2 := readLE1_eq h2
                  have e3 := readLE1_eq h3
                  have e4 := decCompact_eq h4
                  obtain ⟨e5, hklen⟩ := readKeys_eq nk r4 keys' r5 h5
                  obtain ⟨e6, _⟩ := takeN_eq h6
                  have e7 := decCompact_eq h7
                  obtain ⟨e8, hilen⟩ := readIxs_eq ni r7 ixs' r8 h8
                  rw [e1, e2, e3, e4, e5, e6, e7, e8]
                  simp [hklen, hilen, List.append_assoc]

def encMsg (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++
    [UInt8.ofNat m.header.numSig, UInt8.ofNat m.header.numROSigned,
      UInt8.ofNat m.header.numROUnsigned] ++ encCompact m.keys.length ++
    m.keys.flatten ++ m.blockhash ++ encCompact m.ixs.length ++
    (m.ixs.map encIx).flatten ++ (if m.versioned then [0] else [])

theorem lookupsTail_eq {r : Bytes} (h : lookupsTail r = .ok ()) : r = [0] := by
  cases hd : decCompact r with
  | none => simp [lookupsTail, hd] at h
  | some p =>
    obtain ⟨n, r'⟩ := p
    cases n with
    | zero =>
      cases r' with
      | nil =>
        have := decCompact_eq hd
        simp [encCompact] at this
        exact this
      | cons x xs => simp [lookupsTail, hd] at h
    | succ n => simp [lookupsTail, hd] at h

theorem except_bind_ok {α β : Type} (a : α) (f : α → Except Reason β) :
    (Except.ok a >>= f) = f a := rfl

theorem except_bind_error {α β : Type} (e : Reason) (f : α → Except Reason β) :
    (Except.error e >>= f) = Except.error e := rfl

theorem except_pure_bind {α β : Type} (a : α) (f : α → Except Reason β) :
    (pure a >>= f) = f a := rfl

theorem except_map_ok {α β : Type} (a : α) (f : α → β) :
    (f <$> (Except.ok a : Except Reason α)) = Except.ok (f a) := rfl

theorem except_map_error {α β : Type} (e : Reason) (f : α → β) :
    (f <$> (Except.error e : Except Reason α)) = Except.error e := rfl

theorem need_some {α : Type} (a : α) : need (some a) = Except.ok a := rfl

theorem need_none {α : Type} : need (none : Option α) = Except.error Reason.malformed := rfl

theorem decodeMessage_eq {bs : Bytes} {m : Msg} (h : decodeMessage bs = .ok m) :
    bs = encMsg m := by
  cases bs with
  | nil => simp [decodeMessage, except_bind_error, except_map_error] at h
  | cons b0 r0 =>
    by_cases hb : b0 < 0x80
    · cases hd : decodeBody (b0 :: r0) with
      | none => simp [decodeMessage, hb, hd, need, except_bind_error, except_map_error] at h
      | some p =>
        obtain ⟨header, keys, bh, ixs, rest⟩ := p
        by_cases hrest : rest = []
        · simp [decodeMessage, hb, hd, need, hrest, except_bind_ok, except_map_error] at h
          cases h
          have e := decodeBody_eq hd
          rw [hrest] at e
          simp [encMsg, e, List.append_assoc]
        · simp [decodeMessage, hb, hd, need, hrest, except_bind_ok, except_map_error] at h
    · by_cases hb2 : b0 = 0x80
      · subst hb2
        cases hd : decodeBody r0 with
        | none => simp [decodeMessage, hb, hd, need, except_bind_error, except_map_error] at h
        | some p =>
          obtain ⟨header, keys, bh, ixs, rest⟩ := p
          cases ht : lookupsTail rest with
          | error e => simp [decodeMessage, hb, hd, need, ht, except_bind_ok, except_map_error] at h
          | ok u =>
            cases u
            have hrest : rest = [0] := lookupsTail_eq ht
            simp [decodeMessage, hb, hd, need, ht, except_bind_ok, except_map_ok, except_map_error] at h
            cases h
            have e := decodeBody_eq hd
            rw [hrest] at e
            simp [encMsg, e, List.append_assoc]
      · simp [decodeMessage, hb, hb2, except_bind_error, except_map_error] at h

theorem decodeTx_eq {bs : Bytes} {m : Msg} (h : decodeTx bs = .ok m) :
    ∃ sigs body : Bytes, sigs.length = 64 * m.header.numSig ∧
      bs = encCompact m.header.numSig ++ sigs ++ body ∧ decodeMessage body = .ok m := by
  cases h1 : decCompact bs with
  | none => simp [decodeTx, need, h1, except_bind_error, except_map_error] at h
  | some p1 =>
    obtain ⟨ns, r1⟩ := p1
    cases h2 : takeN (64 * ns) r1 with
    | none => simp [decodeTx, need, h1, h2, except_bind_ok, except_bind_error, except_map_error] at h
    | some p2 =>
      obtain ⟨sigs, r2⟩ := p2
      cases h3 : decodeMessage r2 with
      | error e => simp [decodeTx, need, h1, h2, h3, except_bind_ok, except_bind_error, except_map_error] at h
      | ok m' =>
        by_cases hns : ns = m'.header.numSig
        · subst hns
          simp [decodeTx, need, h1, h2, h3, except_bind_ok, except_map_error] at h
          cases h
          have e1 := decCompact_eq h1
          obtain ⟨e2, hslen⟩ := takeN_eq h2
          refine ⟨sigs, r2, ?_, ?_, h3⟩
          · rw [hslen]
          · rw [e1, e2, List.append_assoc]
        · simp [decodeTx, need, h1, h2, h3, hns, except_bind_ok, except_map_error] at h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, body, hlen, hb, hbody⟩ := decodeTx_eq h
  obtain ⟨sigs', body', hlen', hb', hbody'⟩ := decodeTx_eq h'
  have e : body = encMsg m := decodeMessage_eq hbody
  have e' : body' = encMsg m := decodeMessage_eq hbody'
  exact ⟨sigs, sigs', encMsg m, hlen, hlen', by rw [hb, e], by rw [hb', e']⟩
