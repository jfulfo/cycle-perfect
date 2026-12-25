import DK.RomFile
namespace DK
/-- c_5et_g.bin of Donkey Kong, US set 1: the 4 KB at address 0000 (hex) -/
def rom0 : Nat := rom_file% "c_5et_g.bin"
theorem rom0_sha1 : Sha1.sha1 rom0 64 = 0xd76ebecfea1af098d843ee7e578e480cd658ac1a := by decide +kernel
theorem rom0_size : rom0 < 2 ^ 32768 := by decide +kernel
end DK
