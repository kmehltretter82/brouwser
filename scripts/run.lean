import Brouwser.IZF.Cli

-- Driver for `scripts/brouwser`. The arguments arrive in BROUWSER_ARGS, separated by newlines.
#eval show IO Unit from do
  let args := ((← IO.getEnv "BROUWSER_ARGS").getD "").splitOn "\n"
  let code ← Brouwser.IZF.Cli.run (args.filter (· ≠ ""))
  if code ≠ 0 then throw (IO.userError s!"exit code {code}")
