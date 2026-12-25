import Statement
/-! Prints the statement, everything it assumes, and the axioms. `check.sh` compares the output with `checks/Report.expected`. -/
#print Barn.Code.Shows
#print Barn.Code.Chips
#print Mach.Sym.Known
#print Barn.Code.gooseTouched
#print Barn.Code.buildingTouched
#print Barn.Code.Steps
#print Barn.Code.Exec
#print Barn.Code.MFinished
#print Mach.Atari.PowerOn
#check @barnstorming_bounds
#check @Barn.Code.machine_runs
#check @Barn.Code.boot_runs
#print axioms barnstorming_bounds
#print axioms Barn.Code.machine_runs
#print axioms Barn.Code.boot_runs
