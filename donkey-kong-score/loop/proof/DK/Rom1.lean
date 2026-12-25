import DK.RomFile
namespace DK
/-- c_5ct_g.bin of Donkey Kong, US set 1: the 4 KB at address 1000 (hex) -/
def rom1 : Nat := rom_file% "c_5ct_g.bin"
theorem rom1_sha1 : Sha1.sha1 rom1 64 = 0xacb11a8fbdbb3ab46068385fe465f681e3c824bd := by decide +kernel
theorem rom1_size : rom1 < 2 ^ 32768 := by decide +kernel
end DK
