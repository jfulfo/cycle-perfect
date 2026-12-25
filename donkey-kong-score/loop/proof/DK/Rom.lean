import DK.Rom0
import DK.Rom1
import DK.Rom2
import DK.Rom3
namespace DK
/-- the 16 KB program ROM at address 0, lowest address in the lowest byte -/
def rom : Nat := rom0 ||| rom1 <<< 32768 ||| rom2 <<< 65536 ||| rom3 <<< 98304
end DK
