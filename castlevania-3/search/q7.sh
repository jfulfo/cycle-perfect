# q7.sh NPROC SECS TAG files : vz.sh with the settings of the last searches
cd "$(dirname "$0")"
export XB=${XB:-1} SAVER=1 BACK=${BACK:-130} NN=1 OPP=1; bash vz.sh $1 $2 $3 "${@:4}" | cut -c1-230 | grep "^ENDING\|^SUM\|^END\|^file"
