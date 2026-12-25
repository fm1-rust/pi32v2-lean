import Pi32v2.Proofs

/-!
# A two-byte signed halving operation

On the FM-1 the halfword a18b shifts r0 into r3. A caller that reads
carry after the instruction can observe whether the input was odd.
Prove the complete transition so a later optimization cannot assume that
equal destination words alone make two instruction sequences equivalent.
-/

namespace Pi32v2

/-- The low byte selects r0 as source and r3 as destination. The high
byte specifies a one-bit shift. This statement starts at the fetched
bytes, so changing a register field changes the proof obligation. -/
theorem half_step (s : State) (even : s.pc.toNat % 2 = 0)
    (loaded : (s.mem s.pc, s.mem (s.pc + 1)) = (0x8b, 0xa1)) :
    let x := s.reg 0
    let y := x.sshiftRight 1
    step s = some {
      reg := fun r => if r = 3 then y else s.reg r
      mem := s.mem
      flags := ⟨y.msb, y == 0, x.getLsbD 0, s.flags.v⟩
      pc := s.pc + 2 } := by
  exact step_encoded s ⟨3, 0, 1⟩ even loaded

/-- Gain 64 in units of 1/128 gives floor(64 x / 128) PCM counts.
Within the signed 24-bit range the product fits a signed 32-bit word
and the result fits the original rails. Neither saturation changes it. -/
theorem half_q23 (s : State) (even : s.pc.toNat % 2 = 0)
    (loaded : (s.mem s.pc, s.mem (s.pc + 1)) = (0x8b, 0xa1))
    (valid : -2^23 ≤ (s.reg 0).toInt ∧ (s.reg 0).toInt < 2^23) :
    ∃ t, step s = some t ∧
      (t.reg 3).toInt = max (-2^23) (min (2^23 - 1) ((s.reg 0).toInt * 64 / 128)) := by
  -- Use the decoded signed result, then cancel the common factor of
  -- 64 inside the floor. In particular, a negative half-count stays -1.
  refine ⟨_, half_step s even loaded, ?_⟩
  change ((s.reg 0).sshiftRight 1).toInt = _
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  omega

end Pi32v2
