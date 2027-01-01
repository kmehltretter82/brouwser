import Brouwser.IZF.Json

/-! Output path checks shared by the CLI and the elaborator commands.
    Keep these outside the pinned copy of the upstream JSON adapter. -/

namespace Brouwser.IZF
open System

/-- Resolve directory aliases even when the file has yet to be created. -/
private def destination (path : FilePath) : IO FilePath := do
  if ← path.pathExists then return ← IO.FS.realPath path
  let some file := path.fileName | throw (IO.userError s!"expected an output file: {path}")
  return (← IO.FS.realPath (path.parent.getD ".")) / file

def certifyFiles (t : Theory) (c : Certificate) (paths : Option (String × String)) :
    IO (Except String Unit) := do
  if let some (out, goal) := paths then
    if out == goal || (← destination out) == (← destination goal) then
      return .error "expected two distinct paths"
  certify t c paths

end Brouwser.IZF
