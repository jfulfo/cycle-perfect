# usage: build10.sh APPDIR NH.CS    makes APPDIR/nh10.dll for .NET 10 with the installed SDK's compiler (no project, no NuGet, no network). Start: dotnet APPDIR/nh10.dll seg ...
SDK=$(ls -d "/c/Program Files/dotnet/sdk/10."* | tail -1); REF=$(ls -d "/c/Program Files/dotnet/packs/Microsoft.NETCore.App.Ref/10."*/ref/net10.0 | tail -1); D=$1/dll; W(){ cygpath -w "$1"; }
r=(); for f in "$REF"/*.dll; do r+=("/r:$(W "$f")"); done; for x in Emulation.Common Emulation.Cores Common; do r+=("/r:$(W "$D/BizHawk.$x.dll")"); done
MSYS_NO_PATHCONV=1 dotnet "$(W "$SDK/Roslyn/bincore/csc.dll")" /nologo /noconfig /nostdlib+ /platform:x64 /optimize+ /nowarn:1701,1702 /out:"$(W "$1")\\nh10.dll" "${r[@]}" "$(W "$2")" &&
cat > "$1/nh10.runtimeconfig.json" <<'J'
{ "runtimeOptions": { "tfm": "net10.0", "framework": { "name": "Microsoft.NETCore.App", "version": "10.0.0" }, "configProperties": { "System.GC.Server": false, "System.GC.Concurrent": false, "System.Runtime.TieredCompilation": true, "System.Runtime.TieredPGO": true } } }
J
