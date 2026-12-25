/-! SHA-1 of a byte string given as one big number (lowest byte first), written so that the kernel can run it.
Copied from the project `dragster` next door (Dragster/Machine/Sha1.lean) with its namespace changed. -/

namespace Barn.Sha1

def rotl (n x : Nat) : Nat := (x <<< n ||| x >>> (32 - n)) % 4294967296

/-- Message word: four bytes, most significant first, of the padded message. -/
def word (msg i : Nat) : Nat :=
  let b k := msg >>> (8 * (4 * i + k)) % 256
  b 0 * 16777216 + b 1 * 65536 + b 2 * 256 + b 3

/-- Append `0x80` and the bit length (`len` is a multiple of 64 here: the padding is one whole block). -/
def pad (data len : Nat) : Nat :=
  data ||| 0x80 <<< (8 * len) ||| ((List.range 8).foldl (fun acc k =>
    acc ||| (8 * len >>> (8 * k) % 256) <<< (8 * (len + 63 - k))) 0)

/-- 80 rounds; `w` holds the last 16 schedule words, oldest first, packed in 32-bit fields. -/
def rounds : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat × Nat
  | 0, _, _, a, b, c, d, e => (a, b, c, d, e)
  | n + 1, t, w, a, b, c, d, e =>
    let w0 := w % 4294967296
    let f := bif Nat.blt t 20 then (b &&& c) ||| ((4294967295 - b) &&& d)
      else bif Nat.blt t 40 then b ^^^ c ^^^ d
      else bif Nat.blt t 60 then (b &&& c) ||| (b &&& d) ||| (c &&& d)
      else b ^^^ c ^^^ d
    let k := bif Nat.blt t 20 then 0x5A827999 else bif Nat.blt t 40 then 0x6ED9EBA1
      else bif Nat.blt t 60 then 0x8F1BBCDC else 0xCA62C1D6
    let a' := (rotl 5 a + f + e + k + w0) % 4294967296
    let x := rotl 1 (w0 ^^^ (w >>> 64 % 4294967296) ^^^ (w >>> 256 % 4294967296) ^^^ (w >>> 416 % 4294967296))
    rounds n (t + 1) (w >>> 32 ||| x <<< 480) a' a (rotl 30 b) c d

def packBlock (msg i : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => packBlock msg i n (acc <<< 32 ||| word msg (16 * i + n))

def blocks (msg : Nat) : Nat → Nat → Nat × Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat × Nat
  | 0, _, h => h
  | n + 1, i, (a, b, c, d, e) =>
    match rounds 80 0 (packBlock msg i 16 0) a b c d e with
    | (a', b', c', d', e') => blocks msg n (i + 1) ((a + a') % 4294967296, (b + b') % 4294967296,
        (c + c') % 4294967296, (d + d') % 4294967296, (e + e') % 4294967296)

/-- SHA-1 of the `64 * n` bytes in `data`. -/
def sha1 (data n : Nat) : Nat :=
  match blocks (pad data (64 * n)) (n + 1) 0 (0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0) with
  | (a, b, c, d, e) => (((a <<< 32 ||| b) <<< 32 ||| c) <<< 32 ||| d) <<< 32 ||| e

end Barn.Sha1
