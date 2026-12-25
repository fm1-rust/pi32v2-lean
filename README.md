# pi32v2-lean

An executable Lean 4 model of the 16-bit immediate arithmetic right shift
on the JieLi AC791N in the M-VAVE FM-1. This first instruction is enough
to ask whether a two-byte sequence can implement fixed-point half gain.

On the FM-1, bytes `8b a1` encode `r3 = r0 >>> 1`. For example, the
[captured execution](Tests/Captures.lean) starts with r0 = 127 and ends
with r3 = 63 and carry set. For a negative odd input the distinction
between division and arithmetic shift matters. A shift of -3 gives -2.

## Build and replay

With elan installed, the pinned Lean toolchain supplies all dependencies.
The package imports only Lean's standard prelude.

```sh
lake build
lake env leanchecker Pi32v2 Tests
```

The build includes [twelve FM-1 observations](Tests/Captures.lean) and
[boundary tests](Tests.lean). CI also exports the main proofs to Nanoda
with an explicit [axiom allowlist](nanoda.json).

## What is proved

* [Pi32v2.lean](Pi32v2.lean) defines the bytes, registers, N/Z/C/V flags,
  memory, PC, and the fetch, decode, and execute functions. The five count
  bits denote 1 through 31 directly and 32 when zero. Using a natural
  count avoids a shift operator that reduces the count modulo 32.
* [Pi32v2.Proofs](Pi32v2/Proofs.lean) proves both codec round trips, then
  connects loaded bytes to execution. For any source word x and effective
  count n the signed result is floor(x / 2^n). The proof covers in-place
  shifts. Memory, other registers, and V are preserved. The PC advances
  two bytes modulo 2^32.
* [Pi32v2.Half](Pi32v2/Half.lean) specializes the transition to `8b a1`.
  N and Z describe the result and C is the old low bit of r0. For a
  sign-extended 24-bit PCM input, r3 equals the clipped gain-64 result
  in units of 1/128. A caller replacing a gain operation must account
  for the changed flags as well as the destination register.

The proofs are relative to this scalar model. The caller identifies a
valid, even instruction boundary in stable byte-addressed memory. Fetch
faults, interrupts, hardware loops, conditional blocks, parallel packets,
and timing are outside its scope. `none` means the model declines the
instruction. Hardware captures test the assumptions on a finite sample.

## Optional WaveGraph check

[Examples/WaveGraph.lean](Examples/WaveGraph.lean) proves that the word
in r3 agrees bit for bit with `WaveGraph.Q23.gain sample 64`. It imports
the actual [WaveGraph proof](https://github.com/wavegraph-audio/wavegraph/blob/80c5539c804e37118261dbf57d3a8fdab3df5cd8/wavegraph-lean/WaveGraph/Q23.lean).
Compile its self-contained Q23 source under this project's toolchain to
avoid mixing compiled modules from different Lean versions.

```sh
wg=../wavegraph/wavegraph-lean
mkdir -p .lake/build/lib/lean/WaveGraph
lean -R "$wg" -o .lake/build/lib/lean/WaveGraph/Q23.olean "$wg/WaveGraph/Q23.lean"
lake env lean -DwarningAsError=true Examples/WaveGraph.lean
```

## Optional LLVM comparison

With the pi32v2 LLVM tools on PATH, ask LLVM to assemble all 8 x 8 x 32
operand triples and compare the resulting 4,096 bytes with Lean's encoder.

```sh
lake env lean -DwarningAsError=true --run Examples/Emit.lean asm > .lake/asr.s
lake env lean -DwarningAsError=true --run Examples/Emit.lean bytes > .lake/lean.bin
llvm-mc -triple=pi32v2 -mcpu=ac791n -filetype=obj .lake/asr.s -o .lake/asr.o
llvm-objcopy -O binary --only-section=.text .lake/asr.o .lake/llvm.bin
test "$(wc -c < .lake/lean.bin)" -eq 4096
cmp .lake/lean.bin .lake/llvm.bin
```

## Reuse and provenance

Consumers such as NoCompiler need only `Pi32v2.lean`. Keep target-specific
lowering and application proofs outside that module so each consumer can
review what it assumes about hardware.

The code is licensed under [Apache-2.0](LICENSE). The encoding and FM-1
observations come from Julius Vitkauskas's
[pi32v2-isa](https://github.com/jvitkauskas/pi32v2-isa/tree/252f224d3f35598d65120ec32558a6cc2166785e)
under CC0-1.0. Source files link to the relevant rows.
