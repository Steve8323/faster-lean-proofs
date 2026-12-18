import Control
import TinyVM.BenchDefs
import TinyVM.BroadAlgDefs
import TinyVM.SHA256
namespace Item0
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.BroadAlg
#time theorem measured : checkCrc32Equiv = true := by decide +kernel
end Item0
namespace Item1
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.SHA256
#time theorem measured : checkNistVectors = true := by decide +kernel
end Item1
namespace Item2
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.BroadAlg
#time theorem measured : checkBst300 = true := by decide +kernel
end Item2
namespace Item3
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.Bench
#time theorem measured : checkKoggeStone64 500 = true := by decide +kernel
end Item3
namespace Item4
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.Bench
#time theorem measured : checkMersenne127 = true := by decide +kernel
end Item4
namespace Item5
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.Bench
#time theorem measured : wfGcd ((2 ^ 200) - 1) ((2 ^ 150) - 1) = (2 ^ 50) - 1 := by decide +kernel
end Item5
namespace Item6
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

open TinyVM.DecideBench
#time theorem measured : trojanFalse 42 = false := by decide +kernel
end Item6
