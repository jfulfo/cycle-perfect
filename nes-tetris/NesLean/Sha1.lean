/- SHA-1, only used to name the program (from the gb-lean project). -/
namespace NES

def sha1 (msg : ByteArray) : String := Id.run do
  let ml := msg.size
  let mut b := msg.push 0x80
  while b.size % 64 != 56 do b := b.push 0
  for i in [0:8] do b := b.push ((8 * ml) >>> (8 * (7 - i))).toUInt8
  let rol (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
  let mut h : Array UInt32 := #[0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0]
  for blk in [0:b.size / 64] do
    let mut w : Array UInt32 := #[]
    for i in [0:16] do
      let o := 64 * blk + 4 * i
      w := w.push ((List.range 4).foldl (fun a k => (a <<< 8) ||| (b.get! (o + k)).toUInt32) 0)
    for i in [16:80] do
      w := w.push (rol (w[i-3]! ^^^ w[i-8]! ^^^ w[i-14]! ^^^ w[i-16]!) 1)
    let mut (a, b', c, d, e) := (h[0]!, h[1]!, h[2]!, h[3]!, h[4]!)
    for i in [0:80] do
      let (f, k) : UInt32 × UInt32 :=
        if i < 20 then ((b' &&& c) ||| ((b' ^^^ 0xFFFFFFFF) &&& d), 0x5A827999)
        else if i < 40 then (b' ^^^ c ^^^ d, 0x6ED9EBA1)
        else if i < 60 then ((b' &&& c) ||| (b' &&& d) ||| (c &&& d), 0x8F1BBCDC)
        else (b' ^^^ c ^^^ d, 0xCA62C1D6)
      let t := rol a 5 + f + e + k + w[i]!
      (a, b', c, d, e) := (t, a, rol b' 30, c, d)
    h := #[h[0]! + a, h[1]! + b', h[2]! + c, h[3]! + d, h[4]! + e]
  let hex (x : UInt32) : String :=
    String.ofList ((List.range 8).map fun i => Nat.digitChar ((x.toNat >>> (4 * (7 - i))) % 16))
  return String.join (h.toList.map hex)

end NES
