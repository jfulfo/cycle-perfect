import DK.RomFile
namespace DK
/-- c_5at_g.bin of Donkey Kong, US set 1: the 4 KB at address 3000 (hex) -/
def rom3 : Nat := rom_file% "c_5at_g.bin"
theorem rom3_sha1 : Sha1.sha1 rom3 64 = 0x3fe3599f6fa7c496f782053ddf7bacb453d197c4 := by decide +kernel
theorem rom3_size : rom3 < 2 ^ 32768 := by decide +kernel
end DK
