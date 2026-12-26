# usage: build.sh APPDIR    makes APPDIR/nh.exe with the C# compiler of Windows
D=$(cygpath -w "$1/dll"); FW=/c/Windows/Microsoft.NET/Framework64/v4.0.30319; F=$(ls -d "/c/Program Files (x86)/Reference Assemblies/Microsoft/Framework/.NETFramework/v4.8/Facades" 2>/dev/null)
NS=$(ls "$FW"/netstandard.dll /c/Windows/Microsoft.NET/assembly/GAC_MSIL/netstandard/*/netstandard.dll 2>/dev/null | head -1)
MSYS_NO_PATHCONV=1 "$FW/csc.exe" /nologo /platform:x64 /optimize+ /out:"$(cygpath -w "$1/nh.exe")" /r:"$D\\BizHawk.Emulation.Common.dll" /r:"$D\\BizHawk.Emulation.Cores.dll" /r:"$D\\BizHawk.Common.dll" /r:"$D\\System.ValueTuple.dll" /r:"$(cygpath -w "$NS")" "$(cygpath -w "$(dirname "$0")/nh.cs")"
