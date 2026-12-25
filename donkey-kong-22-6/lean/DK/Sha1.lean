/-! SHA-1 of a byte string given as one big number (lowest byte first), written so that the kernel can run it.  Used only to say
*which* ROM a theorem is about.  After the Dragster proof in this repository (dragster/Dragster/Machine/Sha1.lean); here every intermediate value is forced to a
number at once, which keeps the kernel's memory use small. -/

namespace DK.Sha1

/-- `force n k = k n`; the match makes the kernel compute `n` before it goes on -/
def force {α : Type} (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (m + 1)
theorem force_eq {α : Type} (n : Nat) (k : Nat → α) : force n k = k n := by cases n <;> rfl

def rotl (n x : Nat) : Nat := (x <<< n ||| x >>> (32 - n)) % 4294967296

/-- Message word `i` of a 64-byte block: four bytes, most significant first. -/
def word (blk i : Nat) : Nat :=
  let b k := blk >>> (8 * (4 * i + k)) % 256
  b 0 * 16777216 + b 1 * 65536 + b 2 * 256 + b 3

/-- The last block when the length `len` is a multiple of 64: `0x80`, zeros, and the bit length, most significant byte first. -/
def padBlock (len : Nat) : Nat :=
  0x80 ||| (List.range 8).foldl (fun acc k => acc ||| ((8 * len) >>> (8 * k) % 256) <<< (8 * (63 - k))) 0

/-- 80 rounds; `w` holds the last 16 schedule words, oldest first, packed in 32-bit fields. -/
def rounds {α : Type} (fin : Nat → Nat → Nat → Nat → Nat → α) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α
  | 0, _, _, a, b, c, d, e => fin a b c d e
  | n + 1, t, w, a, b, c, d, e =>
    let f := bif Nat.blt t 20 then (b &&& c) ||| ((4294967295 - b) &&& d)
      else bif Nat.blt t 40 then b ^^^ c ^^^ d
      else bif Nat.blt t 60 then (b &&& c) ||| (b &&& d) ||| (c &&& d)
      else b ^^^ c ^^^ d
    let k := bif Nat.blt t 20 then 0x5A827999 else bif Nat.blt t 40 then 0x6ED9EBA1
      else bif Nat.blt t 60 then 0x8F1BBCDC else 0xCA62C1D6
    force ((rotl 5 a + f + e + k + w % 4294967296) % 4294967296) fun a' =>
    force (rotl 1 ((w ^^^ (w >>> 64) ^^^ (w >>> 256) ^^^ (w >>> 416)) % 4294967296)) fun x =>
    force (w >>> 32 ||| x <<< 480) fun w' =>
    force (rotl 30 b) fun b' =>
    force (t + 1) fun t' => rounds fin n t' w' a' a b' c d

def packBlock (blk : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => force (acc <<< 32 ||| word blk n) fun acc' => packBlock blk n acc'

/-- the hash value as one number, `a` in the highest 32 bits -/
def block (blk h : Nat) : Nat :=
  force (packBlock blk 16 0) fun w =>
  force (h >>> 128) fun a => force (h >>> 96 % 4294967296) fun b => force (h >>> 64 % 4294967296) fun c =>
  force (h >>> 32 % 4294967296) fun d => force (h % 4294967296) fun e =>
  rounds (fun a' b' c' d' e' => ((((a + a') % 4294967296) <<< 32 ||| (b + b') % 4294967296) <<< 32 ||| (c + c') % 4294967296) <<< 64 |||
    ((d + d') % 4294967296) <<< 32 ||| (e + e') % 4294967296) 80 0 w a b c d e

def blocks (data len : Nat) : Nat → Nat → Nat
  | 0, h => block (padBlock len) h
  | n + 1, h => force (data % 2 ^ 512) fun blk => force (block blk h) fun h' => force (data >>> 512) fun data' => blocks data' len n h'

/-- SHA-1 of the `64 * n` bytes in `data`. -/
def sha1 (data n : Nat) : Nat := blocks data (64 * n) n 0x67452301EFCDAB8998BADCFE10325476C3D2E1F0

/-- check: 64 times the letter `a`, value from Python's hashlib -/
example : sha1 ((List.range 64).foldl (fun acc _ => acc * 256 + 0x61) 0) 1 = 0x0098ba824b5c16427bd7a1122a5a442a25ec644d := by decide +kernel

end DK.Sha1
