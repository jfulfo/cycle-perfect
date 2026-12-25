import DK.RomFile
namespace DK
/-- c_5bt_g.bin of Donkey Kong, US set 1: the 4 KB at address 2000 (hex) -/
def rom2 : Nat := rom_file% "c_5bt_g.bin"
theorem rom2_sha1 : Sha1.sha1 rom2 64 = 0xc7966261f3a1d3296927e0b6ee1c58039fc53c1f := by decide +kernel
theorem rom2_size : rom2 < 2 ^ 32768 := by decide +kernel
end DK
