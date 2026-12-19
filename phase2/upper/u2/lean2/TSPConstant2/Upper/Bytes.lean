/-
Split into the lean2 library in task S0 (8 December 2026) from `lean_plan/proto/Bytes.lean`;
only the import lines changed. Task F1 (9 December 2026) replaced the names `if_pos` and
`if_neg`, deprecated in Lean 4.36, by `ite_eq_left` and `ite_eq_right` (same statements).
The namespace stays `TSPCheck2.Upper`, as in the prototype
(the prototype soundness files `BlockSound.lean`, `U2Sound.lean` and `Axioms.lean` name it).
Lemmas on 32-bit tables for the phase-2 library (task B5). Core Lean only.
Phase 1 never reads back what its sweeps write, so these lemmas are new; the gathered block of the
U2 check is the only place where a written entry is read in a proof.
-/
import TSPCheck.Upper.Spur

namespace TSPCheck2.Upper

open TSPCheck.Upper

theorem wr32_eq (V : ByteArray) (i v : Nat) : wr32 V i v =
    (((V.set! (4 * i) (UInt8.ofNat v)).set! (4 * i + 1) (UInt8.ofNat (v / 256))).set! (4 * i + 2)
      (UInt8.ofNat (v / 65536))).set! (4 * i + 3) (UInt8.ofNat (v / 16777216)) := rfl

theorem size_wr32 (V : ByteArray) (i v : Nat) : (wr32 V i v).size = V.size := by
  rw [wr32_eq]; simp only [ByteArray.size_set!]

theorem rd32_eq (V : ByteArray) (i : Nat) : rd32 V i =
    if h : 4 * i + 3 < V.size then
      (V.get (4 * i) (by omega)).toNat + 256 * (V.get (4 * i + 1) (by omega)).toNat +
        65536 * (V.get (4 * i + 2) (by omega)).toNat + 16777216 * (V.get (4 * i + 3) h).toNat
    else 0 := rfl

theorem rd32_lt (V : ByteArray) (i : Nat) : rd32 V i < 2 ^ 32 := by
  rw [rd32_eq]
  split
  · have h0 := UInt8.toNat_lt (V.get (4 * i) (by omega))
    have h1 := UInt8.toNat_lt (V.get (4 * i + 1) (by omega))
    have h2 := UInt8.toNat_lt (V.get (4 * i + 2) (by omega))
    have h3 := UInt8.toNat_lt (V.get (4 * i + 3) (by omega))
    omega
  · omega

/-- The byte `k` of `V` read with `get` is the `getElem` of the same index. -/
theorem get_eq (V : ByteArray) (k : Nat) (h : k < V.size) : V.get k h = V[k] := rfl

/-- `rd32` with bounds-free byte reads. -/
theorem rd32_eq' (V : ByteArray) (i : Nat) : rd32 V i =
    if 4 * i + 3 < V.size then
      V[4 * i]!.toNat + 256 * V[4 * i + 1]!.toNat + 65536 * V[4 * i + 2]!.toNat +
        16777216 * V[4 * i + 3]!.toNat
    else 0 := by
  rw [rd32_eq]
  split
  · next h =>
    simp only [get_eq]
    rw [getElem!_pos V (4 * i) (by omega), getElem!_pos V (4 * i + 1) (by omega),
      getElem!_pos V (4 * i + 2) (by omega), getElem!_pos V (4 * i + 3) h]
  · rfl

theorem rd32_wr32_self {V : ByteArray} {i v : Nat} (h : 4 * i + 3 < V.size) (hv : v < 2 ^ 32) :
    rd32 (wr32 V i v) i = v := by
  have hs : 4 * i + 3 < (wr32 V i v).size := by rw [size_wr32]; exact h
  rw [rd32_eq', ite_eq_left hs, wr32_eq]
  simp (disch := (simp only [ByteArray.size_set!]; omega)) only [ByteArray.getElem!_set!]
  simp
  rw [ByteArray.getElem!_set!_self _ _ _ (by omega)]
  simp
  omega

theorem rd32_wr32_ne {V : ByteArray} {i j v : Nat} (hij : i ≠ j) :
    rd32 (wr32 V i v) j = rd32 V j := by
  rw [rd32_eq', rd32_eq', size_wr32, wr32_eq]
  split
  · next hs =>
    simp (disch := omega) only [ByteArray.getElem!_set!_ne]
  · rfl

theorem size_zeroBytesGo : ∀ (k : Nat) (a : ByteArray), (zeroBytesGo k a).size = a.size + k
  | 0, a => by simp [zeroBytesGo]
  | k + 1, a => by
    rw [zeroBytesGo, size_zeroBytesGo k, ByteArray.size_push]; omega

theorem size_zeroBytes (n : Nat) : (zeroBytes n).size = n := by
  unfold zeroBytes
  rw [size_zeroBytesGo]
  show (ByteArray.emptyWithCapacity n).data.size + n = n
  have : (ByteArray.emptyWithCapacity n).data.size = 0 := rfl
  omega

end TSPCheck2.Upper
