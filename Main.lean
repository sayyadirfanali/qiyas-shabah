import Qiyas.Interface

open Lean Qiyas

def handle (line : String) : String :=
  match (Json.parse line >>= fromJson? : Except String Query) with
  | .ok q    => (toJson (respondTo q)).compress
  | .error e =>
    (Json.mkObj [("status", Json.str "error"), ("message", Json.str e)]).compress

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return
  stdout.putStrLn (handle line)
  stdout.flush
  loop stdin stdout

def main (args : List String) : IO Unit := do
  if args.contains "--cases" then
    IO.println (toJson allRecords).pretty
  else
    loop (← IO.getStdin) (← IO.getStdout)
