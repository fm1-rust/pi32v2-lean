import Pi32v2

/-!
# From instruction bytes to a signed quotient

Encoding and decoding must agree in both directions. Otherwise a proof
about the chosen registers might apply to a different instruction at the
same address. Once the halfword has been identified, the execution proof
connects its output bits to signed division and accounts for the rest of
the visible state.
-/

namespace Pi32v2

/-- Every choice of low registers and encoded count survives assembly. -/
theorem decode_encode (i : Asr) : decode (encode i).1 (encode i).2 = some i := by
  -- The largest low byte is 136 + 16 x 7 + 7 = 255. The high byte
  -- reaches 160 + 31 = 191. Neither conversion wraps at 256.
  rcases i with ⟨⟨d, hd⟩, ⟨s, hs⟩, ⟨n, hn⟩⟩
  simp only [encode, decode, BitVec.toNat_ofNat]
  split
  · simp only [Option.some.injEq, Asr.mk.injEq, Fin.mk.injEq]
    omega
  · omega

/-- Every accepted halfword re-encodes byte for byte. This rules out
aliases that would silently discard bits outside the three fields. -/
theorem encode_decode {lo hi : Byte} {i : Asr} (h : decode lo hi = some i) :
    encode i = (lo, hi) := by
  unfold decode at h
  split at h
  · cases h
    -- Recover the low byte from its two nibbles and the high byte
    -- from its three-bit tag and five-bit count. Both are bytes.
    have hlo := lo.isLt
    have hhi := hi.isLt
    apply Prod.ext <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [encode, BitVec.toNat_ofNat] <;> omega
  · contradiction

/-- At an even PC, if the two bytes in memory encode i, instruction
fetch and decoding yield precisely its ordinary register transition. -/
theorem step_encoded (s : State) (i : Asr) (even : s.pc.toNat % 2 = 0)
    (loaded : (s.mem s.pc, s.mem (s.pc + 1)) = encode i) :
    step s = some (exec i s) := by
  have lo : s.mem s.pc = (encode i).1 := congrArg Prod.fst loaded
  have hi : s.mem (s.pc + 1) = (encode i).2 := congrArg Prod.snd loaded
  unfold step
  rw [lo, hi, decode_encode]
  simp [guard, even]

/-- The destination represents floor(x / 2^n), including for a negative
word with a nonzero discarded remainder. The divisor is positive, so
Lean's Euclidean division is exactly the floor. -/
theorem signed_result (i : Asr) (s : State) :
    ((exec i s).reg i.dest).toInt = (s.reg i.source).toInt / 2 ^ i.amount := by
  simp [exec, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]

/-- A frame condition for using this instruction inside a longer program.
Only the destination, the PC, and N, Z, and C may change. -/
theorem preserves (i : Asr) (s : State) :
    (∀ r, r ≠ i.dest → (exec i s).reg r = s.reg r) ∧
    (exec i s).mem = s.mem ∧ (exec i s).flags.v = s.flags.v ∧
    (exec i s).pc = s.pc + 2 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r other
  simp [exec, other]

end Pi32v2
