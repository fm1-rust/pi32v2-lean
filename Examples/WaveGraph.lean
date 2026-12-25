import Pi32v2.Half
import WaveGraph.Q23

/-!
# The WaveGraph half-gain route

This optional example uses WaveGraph's own gain definition and proof.
It assumes the sample is already in r0, and the caller accepts the flag
effects in `Pi32v2.half_step`. No calling convention is implied.
-/

open Pi32v2

/-- The two bytes at the PC implement gain level 64 for one valid sample.
The result agrees in all 32 bits, including the sign extension. -/
theorem waveGraph_gain64 (s : State) (even : s.pc.toNat % 2 = 0)
    (loaded : (s.mem s.pc, s.mem (s.pc + 1)) = (0x8b, 0xa1))
    (sample : Int32) (input : s.reg 0 = sample.toBitVec)
    (valid : WaveGraph.Q23.Valid sample) :
    ∃ t, step s = some t ∧ t.reg 3 = (WaveGraph.Q23.gain sample 64).toBitVec := by
  -- Instruction fetch determines the entire successor. The WaveGraph
  -- theorem reduces gain to the same sign-extending one-bit shift.
  refine ⟨_, half_step s even loaded, ?_⟩
  change (s.reg 0).sshiftRight 1 = _
  rw [input, WaveGraph.Q23.gain64 sample valid]
  rfl
